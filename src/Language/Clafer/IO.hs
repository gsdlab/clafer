-- | Model files and generated text use UTF-8 independently of the locale.
module Language.Clafer.IO (readFileUtf8, writeFileUtf8) where

import System.IO

-- Consume the input while its handle is open, including decoding errors. A byte order
-- mark at the start, which some editors write, is not part of the text.
readFileUtf8 :: FilePath -> IO String
readFileUtf8 path = withFile path ReadMode $ \h -> do
  hSetEncoding h utf8_bom
  text <- hGetContents h
  length text `seq` return text

writeFileUtf8 :: FilePath -> String -> IO ()
writeFileUtf8 path text = withFile path WriteMode $ \h -> do
  hSetEncoding h utf8
  hPutStr h text
