"""Tests for Clafer packaged documentation link rewriting and verification."""
from pathlib import Path
import tempfile
import unittest

from package_docs import REPO_URL, ROOT, package_docs, read_cabal_version, verify_packaged_docs


class PackageDocsTests(unittest.TestCase):
    def test_rewrites_repository_links_and_preserves_code(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / 'repo'
            dest = Path(temporary) / 'dest'
            (root / 'doc').mkdir(parents=True)
            (root / 'src').mkdir(parents=True)
            (root / 'clafer.cabal').write_text('name: clafer\nversion: 1.2.3\n', encoding='utf-8')
            (root / 'doc/CheatSheet.md').write_text('# Cheat Sheet\n', encoding='utf-8')
            (root / 'src/clafer.cf').write_text('-- grammar\n', encoding='utf-8')
            (root / 'CHANGES.md').write_text('# Changelog\n\nSee [README](README.md#overview).\n', encoding='utf-8')
            (root / 'README.md').write_text(
                '# Clafer\n\n## Overview\n\n'
                '- [Cheat Sheet](doc/CheatSheet.md)\n'
                '- [Grammar](src/clafer.cf)\n'
                '- [Changes](CHANGES.md#changelog)\n'
                '- Inline code `[not a link](missing.md)` stays intact.\n\n'
                '```markdown\n[fenced](also-missing.md)\n```\n',
                encoding='utf-8',
            )

            package_docs(root, dest)

            readme = (dest / 'clafer-README.md').read_text(encoding='utf-8')
            self.assertIn(f'[Cheat Sheet]({REPO_URL}/blob/1.2.3/doc/CheatSheet.md)', readme)
            self.assertIn(f'[Grammar]({REPO_URL}/blob/1.2.3/src/clafer.cf)', readme)
            self.assertIn('[Changes](clafer-CHANGES.md#changelog)', readme)
            self.assertIn('`[not a link](missing.md)`', readme)
            self.assertIn('[fenced](also-missing.md)', readme)

            changes = (dest / 'clafer-CHANGES.md').read_text(encoding='utf-8')
            self.assertIn('[README](clafer-README.md#overview)', changes)

            package_docs(root, dest, doc_ref='custom-ref')
            self.assertIn(
                f'{REPO_URL}/blob/custom-ref/doc/CheatSheet.md',
                (dest / 'clafer-README.md').read_text(encoding='utf-8'),
            )

    def test_missing_repo_target_and_broken_anchor_fail(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / 'repo'
            dest = Path(temporary) / 'dest'
            root.mkdir()
            (root / 'clafer.cabal').write_text('version: 1.2.3\n', encoding='utf-8')
            (root / 'CHANGES.md').write_text('# Changes\n', encoding='utf-8')
            (root / 'README.md').write_text('# Clafer\n\n[missing](doc/nope.md)\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'does not exist in repository'):
                package_docs(root, dest)

            (root / 'README.md').write_text('# Clafer\n\n[broken](#no-such-heading)\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'broken anchor'):
                package_docs(root, dest)

    def test_verify_packaged_docs_rejects_unresolved_relative_link(self):
        with tempfile.TemporaryDirectory() as temporary:
            dest = Path(temporary)
            (dest / 'clafer-README.md').write_text('# Clafer\n\n[Cheat Sheet](doc/CheatSheet.md)\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'unresolved relative link'):
                verify_packaged_docs(dest)

    def test_repository_docs_package_cleanly(self):
        version = read_cabal_version(ROOT)
        with tempfile.TemporaryDirectory() as temporary:
            dest = Path(temporary)
            package_docs(ROOT, dest)
            readme = (dest / 'clafer-README.md').read_text(encoding='utf-8')
            for rel in ('doc/CheatSheet.md', 'doc/clafer.pdf', 'src/clafer.cf', 'doc/rich-and-core-explicit.md'):
                self.assertIn(f'({REPO_URL}/blob/{version}/{rel})', readme)
                self.assertNotIn(f'({rel})', readme)
            self.assertTrue((dest / 'clafer-CHANGES.md').is_file())


if __name__ == '__main__':
    unittest.main()
