module Suite.Graphviz (graphvizTests) where

import Control.Exception (bracket)
import Control.Monad (forM_)
import Data.List (isInfixOf)
import System.Directory
import System.Environment (getEnvironment)
import System.Exit
import System.IO
import System.Process
import Test.Tasty
import Test.Tasty.HUnit

graphvizTests :: TestTree
graphvizTests = testGroup "Optional HTML graphs"
  [testCase name $ checkGraph script success | (name, script, success) <-
    [ ("missing dot", Nothing, False)
    , ("failing dot", Just "printf 'partial-svg'; printf 'render failed' >&2; exit 9", False)
    , ("working dot", Just "printf '<svg>graph-marker</svg>'", True)
    ]]

checkGraph :: Maybe String -> Bool -> Assertion
checkGraph script success = bracket create removeDirectoryRecursive $ \dir -> do
  Just compiler <- findExecutable "clafer"
  environment <- getEnvironment
  let bin = dir ++ "/bin"
      model = dir ++ "/model.cfr"
      childEnv = ("PATH", bin) : filter ((/= "PATH") . fst) environment
  createDirectory bin
  forM_ script $ \body -> do
    let path = bin ++ "/dot"
    writeFile path $ "#!/bin/sh\nwhile IFS= read -r line; do :; done\n" ++ body ++ "\n"
    permissions <- getPermissions path
    setPermissions path permissions{executable = True}
  forM_ ["A\n", "//# STATS\n//# SUMMARY\nA\n//# GRAPH\n"] $ \source -> do
    writeFile model source
    forM_ [False, True] $ \stdoutMode -> do
      let args = ["-s", "-m", "html", "--add-graph", "--add-comments", "--self-contained"]
              ++ ["-o" | stdoutMode] ++ [model]
      (code, out, err) <- readCreateProcessWithExitCode ((proc compiler args){env = Just childEnv}) ""
      assertEqual err ExitSuccess code
      html <- if stdoutMode then return out else readFile (dir ++ "/model.html")
      assertBool "HTML was not saved" ("<html" `isInfixOf` html)
      assertEqual "SVG embedding" success ("<svg>graph-marker</svg>" `isInfixOf` html)
      assertBool "Failed SVG leaked into HTML" (not $ "partial-svg" `isInfixOf` html)
      assertEqual "Warning on stderr" (not success) ("Warning: could not add the HTML graph" `isInfixOf` err)
      assertBool "Warning leaked to stdout" (not $ "Warning:" `isInfixOf` out)
      assertBool "Directive was not expanded" (not $ "<!-- # GRAPH /-->" `isInfixOf` html)
  where
    create = do
      tmp <- getTemporaryDirectory
      (path, handle) <- openTempFile tmp "clafer-graphviz"
      hClose handle
      removeFile path
      createDirectory path
      return path
