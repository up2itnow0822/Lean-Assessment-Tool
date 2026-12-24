"""Check flat working copies from individual file selections without folder mode."""

import io
import unittest
import zipfile

from lean_assess.web import source_archive


class WorkingCopyTests(unittest.TestCase):
    def test_preserve_text_and_labels_without_directories(self):
        sources = {
            "Ω.lean": 'def unicode := "🧺"\ntheorem t : True := by trivial\n',
            "Main.lean": "import Ω\r\ndef main := IO.println unicode\r\n",
        }
        data = source_archive({"files": sources})
        self.assertEqual(data, source_archive({"files": dict(reversed(sources.items()))}))
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            self.assertEqual(archive.namelist(), sorted(sources))
            self.assertIsNone(archive.testzip())
            for entry in archive.infolist():
                self.assertEqual(entry.external_attr >> 16, 0o100600)
                self.assertEqual(entry.compress_type, zipfile.ZIP_STORED)
                self.assertEqual(archive.read(entry).decode("utf-8"), sources[entry.filename])

    def test_unsafe_paths_and_aliases(self):
        for name in [
            "/x.lean",
            "../absent.lean",
            "Folder/F.lean",
            "x\\F.lean",
            "C:Data.lean",
            "NUL.lean",
            "CONIN$.lean",
            "conOUT$.tmp.lean",
            "com1.lean",
            "LPT².tmp.lean",
            ".hidden.lean",
            "-next.lean",
            "NAME.lean",
            "Ｎame.lean",
            "q／file.lean",
            "x\u202e.lean",
            "f.txt",
            "x\0y.lean",
            "µ" * 180 + ".lean",
        ]:
            with self.subTest(name=name), self.assertRaises(ValueError):
                source_archive({"files": {"Name.lean": "def a := 3", name: "def b := 4"}})
        for extra in [{"previous": {}}, {"trusted": True}, {"output": "/out"}]:
            with self.assertRaises(ValueError):
                source_archive({"files": {"A.lean": "def a := 3"}, **extra})
