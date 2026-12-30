"""Package Clafer's README and CHANGES for binary distributions with version-pinned links.

Copies README.md -> <dest>/clafer-README.md and CHANGES.md -> <dest>/clafer-CHANGES.md:
- Relative links to packaged files stay relative and adjust for renamed destinations.
- Relative links to repository-only files/directories are rewritten to GitHub blob/tree URLs
  at the matching release tag (defaults to the version in clafer.cabal).
- Fails if a relative link points to a missing repository path or if any packaged Markdown
  file retains an unresolved relative link or broken local heading anchor.
"""
import argparse
import html
from pathlib import Path
import posixpath
import re
import sys
import unicodedata
import urllib.parse

ROOT = Path(__file__).resolve().parents[1]
REPO_URL = 'https://github.com/gsdlab/clafer'
PACKAGED_DOCS = (
    ('README.md', 'clafer-README.md'),
    ('CHANGES.md', 'clafer-CHANGES.md'),
)
PACKAGED_NON_MD = (
    ('LICENSE', 'LICENSE'),
)

SCHEME_RE = re.compile(r'^[A-Za-z][A-Za-z0-9+.-]*:')
FENCE_OPEN_RE = re.compile(r'^\s{0,3}(`{3,}|~{3,})')
ATX_HEADING_RE = re.compile(r'^\s{0,3}(#{1,6})(?:[ \t]+(.*?))?[ \t]*$')
SETEXT_UNDERLINE_RE = re.compile(r'^\s{0,3}(=+|-+)[ \t]*$')
REF_DEF_RE = re.compile(
    r'^(?P<prefix>\s{0,3}\[(?:\\.|[^\]\\])+\]:[ \t]*)'
    r'(?:<(?P<angle>[^>\n]+)>|(?P<bare>[^\s]+))'
    r'(?P<suffix>.*)$'
)
HTML_ATTR_RE = re.compile(
    r'(?i)(<\s*(?:a|img)\b[^>]*?\b(?:href|src)\s*=\s*)(["\'])([^"\']+)(\2)'
)
HTML_ANCHOR_RE = re.compile(r'(?i)\b(?:id|name)\s*=\s*(["\'])([^"\']+)\1')
CABAL_VERSION_RE = re.compile(r'(?im)^version\s*:\s*([A-Za-z0-9][A-Za-z0-9.\-]*)\s*$')
DOC_REF_RE = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._/\-]*$')


def read_cabal_version(repo_root, cabal_name='clafer.cabal'):
    text = (Path(repo_root) / cabal_name).read_text(encoding='utf-8')
    match = CABAL_VERSION_RE.search(text)
    if not match:
        raise ValueError(f'Missing version in {cabal_name}')
    return match.group(1)


def validate_doc_ref(doc_ref):
    if (not doc_ref or not DOC_REF_RE.fullmatch(doc_ref)
            or '..' in doc_ref or '//' in doc_ref or doc_ref.endswith('/')):
        raise ValueError('Unsafe or invalid documentation revision ref: ' + repr(doc_ref))
    return doc_ref


def is_external_target(target):
    return bool(SCHEME_RE.match(target)) or target.startswith('//')


def _fence_transition(line, fence):
    if fence is None:
        match = FENCE_OPEN_RE.match(line)
        if match:
            token = match.group(1)
            if token[0] == '`' and '`' in line[match.end():]:
                return None, False
            return (token[0], len(token)), True
        return None, False
    char, length = fence
    if re.match(r'^\s{0,3}' + re.escape(char) + r'{' + str(length) + r',}[ \t]*$', line):
        return None, True
    return fence, False


def _skip_inline_code(line, start):
    end = start
    while end < len(line) and line[end] == '`':
        end += 1
    tick_len = end - start
    pos = end
    while pos < len(line):
        if line[pos] == '`':
            close_end = pos
            while close_end < len(line) and line[close_end] == '`':
                close_end += 1
            if close_end - pos == tick_len:
                return close_end
            pos = close_end
        else:
            pos += 1
    return end


def _mask_inline_code(line):
    out = []
    i = 0
    while i < len(line):
        if line[i] == '`':
            nxt = _skip_inline_code(line, i)
            if nxt > i and line[nxt - 1] == '`' and nxt - i >= 2:
                out.append(' ' * (nxt - i))
            else:
                out.append(line[i:nxt])
            i = nxt
        else:
            out.append(line[i])
            i += 1
    return ''.join(out)


def _find_bracket_end(line, open_idx):
    depth = 1
    i = open_idx + 1
    while i < len(line):
        ch = line[i]
        if ch == '\\' and i + 1 < len(line):
            i += 2
            continue
        if ch == '`':
            i = _skip_inline_code(line, i)
            continue
        if ch == '[':
            depth += 1
        elif ch == ']':
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _parse_inline_destination(line, open_paren):
    n = len(line)
    i = open_paren + 1
    while i < n and line[i] in (' ', '\t'):
        i += 1
    if i >= n or line[i] == ')':
        return None
    if line[i] == '<':
        target_start = i + 1
        j = target_start
        while j < n and line[j] != '>':
            if line[j] == '\\' and j + 1 < n:
                j += 2
                continue
            j += 1
        if j >= n:
            return None
        target_end = j
        target_text = line[target_start:target_end]
        k = j + 1
    else:
        target_start = i
        j = i
        paren_depth = 0
        while j < n:
            ch = line[j]
            if ch == '\\' and j + 1 < n:
                j += 2
                continue
            if ch in (' ', '\t'):
                break
            if ch == '(':
                paren_depth += 1
            elif ch == ')':
                if paren_depth == 0:
                    break
                paren_depth -= 1
            j += 1
        target_end = j
        target_text = line[target_start:target_end]
        if not target_text:
            return None
        k = j
    while k < n and line[k] in (' ', '\t'):
        k += 1
    if k < n and line[k] in ('"', "'", '('):
        close_quote = ')' if line[k] == '(' else line[k]
        k += 1
        while k < n and line[k] != close_quote:
            if line[k] == '\\' and k + 1 < n:
                k += 2
                continue
            k += 1
        if k >= n:
            return None
        k += 1
        while k < n and line[k] in (' ', '\t'):
            k += 1
    if k >= n or line[k] != ')':
        return None
    return target_start, target_end, target_text, k


def _transform_line_links(line, lineno, replacer):
    ref_match = REF_DEF_RE.match(line)
    if ref_match:
        angle = ref_match.group('angle')
        target = angle if angle is not None else ref_match.group('bare')
        new_target = replacer(lineno, target)
        formatted = f'<{new_target}>' if angle is not None else new_target
        return ref_match.group('prefix') + formatted + ref_match.group('suffix')

    out = []
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if ch == '\\' and i + 1 < n:
            out.append(line[i:i + 2])
            i += 2
            continue
        if ch == '`':
            nxt = _skip_inline_code(line, i)
            out.append(line[i:nxt])
            i = nxt
            continue
        if ch == '[':
            close_bracket = _find_bracket_end(line, i)
            if close_bracket != -1 and close_bracket + 1 < n and line[close_bracket + 1] == '(':
                parsed = _parse_inline_destination(line, close_bracket + 1)
                if parsed is not None:
                    t_start, t_end, target, close_paren = parsed
                    new_target = replacer(lineno, target)
                    out.append(line[i:t_start])
                    out.append(new_target)
                    out.append(line[t_end:close_paren + 1])
                    i = close_paren + 1
                    continue
        if ch == '<':
            html_match = HTML_ATTR_RE.match(line, i)
            if html_match:
                new_target = replacer(lineno, html_match.group(3))
                out.append(html_match.group(1) + html_match.group(2) + new_target + html_match.group(4))
                i = html_match.end()
                continue
        out.append(ch)
        i += 1
    return ''.join(out)


def github_slug(heading):
    text = re.sub(r'[ \t]+#+[ \t]*$', '', heading.strip())
    text = re.sub(r'!?\[([^\]]*)\]\([^)]*\)', r'\1', text)
    text = re.sub(r'!?\[([^\]]*)\]\[[^\]]*\]', r'\1', text)
    text = re.sub(r'<[^>]+>', '', text)
    text = html.unescape(text).replace('`', '').lower()
    chars = []
    for ch in text:
        if ch in (' ', '-', '_'):
            chars.append(ch)
        else:
            category = unicodedata.category(ch)
            if category and category[0] in ('L', 'N', 'M'):
                chars.append(ch)
    return ''.join(chars).replace(' ', '-')


def extract_anchors(markdown_text):
    anchors = set()
    counts = {}
    fence = None
    previous_text = None

    def register(raw):
        base = github_slug(raw)
        if not base:
            return
        seen = counts.get(base, 0)
        counts[base] = seen + 1
        anchors.add(base if seen == 0 else f'{base}-{seen}')

    for line in markdown_text.splitlines():
        fence, is_fence = _fence_transition(line, fence)
        if is_fence or fence is not None:
            previous_text = None
            continue
        atx = ATX_HEADING_RE.match(line)
        if atx:
            heading_text = atx.group(2) or ''
            if heading_text and not re.fullmatch(r'#+', heading_text.strip()):
                register(heading_text)
            previous_text = None
        elif previous_text is not None and SETEXT_UNDERLINE_RE.match(line):
            register(previous_text)
            previous_text = None
        else:
            stripped = line.strip()
            previous_text = stripped if stripped and not stripped.startswith(('>', '-', '*', '+', '|')) else None
        for match in HTML_ANCHOR_RE.finditer(_mask_inline_code(line)):
            anchor = match.group(2).strip()
            if anchor:
                anchors.add(anchor)
                anchors.add(anchor.lower())
    return anchors


def rewrite_markdown_links(markdown_text, source_rel, dest_rel, packaged_sources, repo_root, repo_url, doc_ref):
    doc_ref = validate_doc_ref(doc_ref)
    repo_url = repo_url.rstrip('/')
    repo_root = Path(repo_root).resolve()
    source_dir = posixpath.dirname(source_rel)
    dest_dir = posixpath.dirname(dest_rel)

    def replace_target(lineno, raw_target):
        if is_external_target(raw_target):
            return raw_target
        path_part, has_hash, fragment = raw_target.partition('#')
        if not path_part:
            return raw_target
        if path_part.startswith('/'):
            raise ValueError(f'{source_rel}:{lineno}: root-relative link {raw_target!r} is not supported')
        decoded_path = urllib.parse.unquote(path_part)
        joined = posixpath.join(source_dir, decoded_path) if source_dir else decoded_path
        repo_rel = posixpath.normpath(joined)
        if repo_rel == '..' or repo_rel.startswith('../'):
            raise ValueError(f'{source_rel}:{lineno}: relative link escapes repository root: {raw_target!r}')
        suffix = ('#' + fragment) if has_hash else ''
        if repo_rel in packaged_sources:
            rel_target = posixpath.relpath(packaged_sources[repo_rel], dest_dir or '.')
            return urllib.parse.quote(rel_target, safe='/') + suffix
        candidate = repo_root if repo_rel == '.' else repo_root.joinpath(*repo_rel.split('/'))
        if candidate.is_file():
            return f'{repo_url}/blob/{doc_ref}/{urllib.parse.quote(repo_rel, safe="/")}{suffix}'
        if candidate.is_dir():
            if repo_rel == '.':
                return f'{repo_url}/tree/{doc_ref}{suffix}'
            return f'{repo_url}/tree/{doc_ref}/{urllib.parse.quote(repo_rel, safe="/")}{suffix}'
        raise ValueError(
            f'{source_rel}:{lineno}: relative link target does not exist in repository: '
            f'{raw_target!r} (resolved to {repo_rel})'
        )

    result = []
    fence = None
    for lineno, raw_line in enumerate(markdown_text.splitlines(keepends=True), 1):
        if raw_line.endswith('\r\n'):
            line, ending = raw_line[:-2], '\n'
        elif raw_line.endswith(('\n', '\r')):
            line, ending = raw_line[:-1], '\n'
        else:
            line, ending = raw_line, ''
        fence, is_fence = _fence_transition(line, fence)
        if is_fence or fence is not None:
            result.append(line + ending)
        else:
            result.append(_transform_line_links(line, lineno, replace_target) + ending)
    return ''.join(result)


def verify_packaged_docs(dest_dir, filenames=None):
    dest_dir = Path(dest_dir).resolve()
    all_files = {p.relative_to(dest_dir).as_posix() for p in dest_dir.rglob('*') if p.is_file()}
    if filenames is None:
        md_rels = sorted(rel for rel in all_files if rel.endswith('.md'))
    else:
        md_rels = sorted(rel for rel in filenames if rel.endswith('.md'))
    texts = {rel: dest_dir.joinpath(*rel.split('/')).read_text(encoding='utf-8') for rel in md_rels}
    anchors_by_file = {rel: extract_anchors(text) for rel, text in texts.items()}
    errors = []

    for rel, text in texts.items():
        rel_dir = posixpath.dirname(rel)
        fence = None
        for lineno, line in enumerate(text.splitlines(), 1):
            fence, is_fence = _fence_transition(line, fence)
            if is_fence or fence is not None:
                continue

            def check_target(line_no, raw_target):
                if is_external_target(raw_target):
                    return raw_target
                path_part, has_hash, fragment = raw_target.partition('#')
                if not path_part:
                    if has_hash:
                        frag = urllib.parse.unquote(fragment).lower()
                        if frag not in anchors_by_file[rel]:
                            errors.append(f'{rel}:{line_no}: broken anchor {raw_target!r}')
                    return raw_target
                if path_part.startswith('/'):
                    errors.append(f'{rel}:{line_no}: absolute link path in packaged doc: {raw_target!r}')
                    return raw_target
                decoded = urllib.parse.unquote(path_part)
                joined = posixpath.join(rel_dir, decoded) if rel_dir else decoded
                target_rel = posixpath.normpath(joined)
                if target_rel in ('.', '..') or target_rel.startswith('../'):
                    errors.append(f'{rel}:{line_no}: relative link escapes bundle root: {raw_target!r}')
                    return raw_target
                if target_rel not in all_files:
                    errors.append(
                        f'{rel}:{line_no}: unresolved relative link {raw_target!r} (missing {target_rel})'
                    )
                    return raw_target
                if has_hash and target_rel in anchors_by_file:
                    frag = urllib.parse.unquote(fragment).lower()
                    if frag not in anchors_by_file[target_rel]:
                        errors.append(
                            f'{rel}:{line_no}: broken anchor in link {raw_target!r} (missing #{frag} in {target_rel})'
                        )
                return raw_target

            _transform_line_links(line, lineno, check_target)

    if errors:
        raise ValueError('Broken documentation link(s) in packaged docs:\n' + '\n'.join('  ' + e for e in errors))


def package_docs(repo_root, dest_dir, doc_ref=None, repo_url=REPO_URL):
    repo_root = Path(repo_root).resolve()
    dest_dir = Path(dest_dir).resolve()
    dest_dir.mkdir(parents=True, exist_ok=True)
    effective_ref = validate_doc_ref(doc_ref if doc_ref is not None else read_cabal_version(repo_root))
    packaged_sources = dict(PACKAGED_DOCS)
    for src, dst in PACKAGED_NON_MD:
        if (dest_dir / dst).is_file():
            packaged_sources[src] = dst

    written = []
    for source, destination in PACKAGED_DOCS:
        rewritten = rewrite_markdown_links(
            (repo_root / source).read_text(encoding='utf-8'),
            source,
            destination,
            packaged_sources,
            repo_root,
            repo_url,
            effective_ref,
        )
        (dest_dir / destination).write_text(rewritten, encoding='utf-8', newline='\n')
        written.append(destination)
    verify_packaged_docs(dest_dir, filenames=written)
    return written


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest', type=Path, help='Destination directory for packaged documentation files')
    parser.add_argument('--root', type=Path, default=ROOT, help='Clafer repository root')
    parser.add_argument('--doc-ref', default=None, help='Git ref for rewritten GitHub URLs (defaults to clafer.cabal version)')
    args = parser.parse_args(argv)
    package_docs(args.root, args.dest, doc_ref=args.doc_ref)


if __name__ == '__main__':
    try:
        main()
    except ValueError as exc:
        print(f'ERROR: {exc}', file=sys.stderr)
        raise SystemExit(1)
