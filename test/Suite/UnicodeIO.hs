module Suite.UnicodeIO (unicodeIOTests) where

import Control.Exception (bracket)
import Control.Monad (forM_)
import qualified Data.ByteString as B
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import System.Directory
import System.Environment (getEnvironment)
import System.Exit (ExitCode (..))
import System.IO
import System.Process
import Test.Tasty
import Test.Tasty.HUnit

unicodeIOTests :: TestTree
unicodeIOTests = testGroup "UTF-8 model I/O"
  [testCase locale $ withDirectory $ checkLocale locale | locale <- ["C", "POSIX"]]

withDirectory :: (FilePath -> IO a) -> IO a
withDirectory = bracket create removeDirectoryRecursive
  where
    create = do
      tmp <- getTemporaryDirectory
      (path, h) <- openBinaryTempFile tmp "clafer-utf8"
      hClose h
      removeFile path
      createDirectory path
      return path

utf8Bytes :: String -> B.ByteString
utf8Bytes = TE.encodeUtf8 . T.pack

checkLocale :: String -> FilePath -> Assertion
checkLocale locale dir = do
  parentEnv <- getEnvironment
  let childEnv = ("LC_ALL", locale) : ("LANG", locale)
               : filter (\(key, _) -> key /= "LC_ALL" && key /= "LANG") parentEnv
      text = "zażółć e\x0301 😀"
      imported = "日本語"
      source = "A -> string = \"" ++ text ++ "\"\n"
      write path = B.writeFile (dir ++ "/" ++ path) . utf8Bytes
      readOutput path = do
        bytes <- B.readFile (dir ++ "/" ++ path)
        assertBool (path ++ " is not UTF-8") $ case TE.decodeUtf8' bytes of
          Left _ -> False
          Right _ -> True
        return bytes
      contains label needle bytes =
        assertBool label $ utf8Bytes needle `B.isInfixOf` bytes
      -- Capture bytes rather than decoding them with the test runner's locale.
      run args input = do
        B.writeFile (dir ++ "/stdin") input
        code <- withBinaryFile (dir ++ "/stdin") ReadMode $ \hin ->
          withBinaryFile (dir ++ "/stdout") WriteMode $ \hout ->
          withBinaryFile (dir ++ "/stderr") WriteMode $ \herr ->
          withCreateProcess ((proc "clafer" ("-s" : args))
            { cwd = Just dir, env = Just childEnv
            , std_in = UseHandle hin, std_out = UseHandle hout, std_err = UseHandle herr }) $
              \_ _ _ process -> waitForProcess process
        out <- readOutput "stdout"
        err <- readOutput "stderr"
        return (code, out, err)
      succeeds args input = do
        (code, out, err) <- run args input
        assertEqual ("Compiler failed: " ++ show (out, err)) ExitSuccess code
        return out
  write "part.cfr" $ "café -> string = \"" ++ imported ++ "\"\n"
  write "model.cfr" $ "//# OPTIONS --import=part.cfr\n" ++ source
  -- Read both the root and an import, and write generated code and metadata.
  _ <- succeeds ["-m", "choco", "-m", "html", "-m", "clafer", "--meta-data", "model.cfr"] B.empty
  forM_ ["model.js", "model.html", "model.des.cfr"] $ \path -> do
    bytes <- readOutput path
    contains (path ++ " lost root text") text bytes
    contains (path ++ " lost imported text") imported bytes
  forM_ ["model.cfr-map", "model.cfr-scope", "model.des.cfr-scope"] readOutput
  -- Validation reads the generated model and captures another compiler's stdout.
  _ <- succeeds ["-m", "clafer", "--core", "--validate", "model.cfr"] B.empty
  readOutput "model.core.cfr" >>= contains "Core lost Unicode text" text
  -- Cover redirected stdin and stdout, including supplementary characters.
  output <- succeeds ["-m", "clafer", "-o"] (utf8Bytes source)
  contains "Standard streams lost Unicode text" text output
  -- Error output must not fail while printing the offending Unicode source.
  write "bad.cfr" $ "// " ++ text ++ "\nA\n[ \"ż😀\" = ]\n"
  (badCode, _, _) <- run ["-m", "html", "--self-contained", "bad.cfr"] B.empty
  assertBool "Malformed model accepted" (badCode /= ExitSuccess)
  readOutput "bad.html" >>= contains "HTML diagnostic lost Unicode text" text
  -- A byte order mark at the start of a file is skipped, and not written to the outputs.
  B.writeFile (dir ++ "/bom.cfr") $ B.pack [0xef, 0xbb, 0xbf] <> utf8Bytes source
  _ <- succeeds ["-m", "clafer", "bom.cfr"] B.empty
  bom <- readOutput "bom.des.cfr"
  contains "BOM model lost Unicode text" text bom
  assertBool "Byte order mark written to the output" $ not $ B.pack [0xef, 0xbb, 0xbf] `B.isInfixOf` bom
  -- Invalid file encoding is rejected, not silently replaced or treated as Latin-1.
  B.writeFile (dir ++ "/invalid.cfr") $ utf8Bytes "// " <> B.pack [0xc3, 0x28]
  (invalidCode, _, _) <- run ["-m", "clafer", "invalid.cfr"] B.empty
  assertBool "Malformed UTF-8 accepted" (invalidCode /= ExitSuccess)
