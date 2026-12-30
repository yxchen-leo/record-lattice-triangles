"""Regression cases for the external signature and row comparators."""
import contextlib
import io
import unittest

from check_enumeration import check_rows, check_shapes, direct_grid
from recount import clean, lattice, row_of
from small_cases import signatures


# The two distinct area-2 classes. A count alone cannot distinguish a swap.
SHAPES = "0:\n1:\n2:\n4,4,8\n4,5,5\n"
ROWS = "n,marked,h,isosceles,oriented,classes\n1,2,3,0,0,0\n2,8,7,2,2,2\n"


class EnumerationTests(unittest.TestCase):
    def test_initial_cases(self):
        self.assertEqual(direct_grid(0), set())
        self.assertEqual(direct_grid(1), set())
        self.assertEqual(direct_grid(2), {(4, 4, 8), (4, 5, 5)})
        self.assertEqual(row_of(2, signatures(2)), (2, 8, 7, 2, 2, 2))

    def test_canonical_sets(self):
        with contextlib.redirect_stdout(io.StringIO()):
            check_shapes(SHAPES, 2)
            check_shapes("0:\n1:\n2:\n4,5,5\n4,4,8\n", 2)
            check_rows(ROWS, 2)

    def test_wrong_shape_same_size(self):
        with self.assertRaisesRegex(ValueError, "Different signature"):
            check_shapes(SHAPES.replace("4,5,5", "5,5,6"), 2)

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            check_shapes(SHAPES + "4,4,8\n", 2)

    def test_unsorted(self):
        with self.assertRaisesRegex(ValueError, "malformed"):
            check_shapes(SHAPES.replace("4,5,5", "5,4,5"), 2)

    def test_lost_empty_block(self):
        with self.assertRaisesRegex(ValueError, "Unexpected signature block"):
            check_shapes(SHAPES.replace("1:\n", ""), 2)

    def test_missing_last_block(self):
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            check_shapes("0:\n1:\n", 2)

    def test_each_column(self):
        for i in range(6):
            with self.subTest(field=i), self.assertRaisesRegex(ValueError, "Lean row 2"):
                fields = [2, 8, 7, 2, 2, 2]
                fields[i] += 1
                check_rows(ROWS.replace("2,8,7,2,2,2", ",".join(map(str, fields))), 2)

    def test_missing_row(self):
        with self.assertRaisesRegex(ValueError, "Expected 2 positive"):
            check_rows(ROWS.split("2,8")[0], 2)

    def test_wrong_header(self):
        with self.assertRaisesRegex(ValueError, "header"):
            check_rows(ROWS.replace("marked,h", "h,marked"), 2)

    def test_clean_divisors(self):
        self.assertEqual([g for g in [1, 2, 3, 5, 9, 13, 14, 25, 39, 65, 169] if clean(g)],
                         [1, 2, 3, 9, 14])
        self.assertEqual([lattice(n) for n in (1, 2, 5, 13, 65)], [3, 7, 15, 39, 195])


if __name__ == "__main__":
    unittest.main()
