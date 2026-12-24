module

import RecordTheorem

/-!
# Regression checks for the finite comparison

All examples are outside the proof closure. The acceptance tests include
both ends of the interval chain. Negative controls cover invalid factors,
altered table values, missing endpoints and equality in a strict test.
-/

open LatticeTriangles.Sieve
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- The initial and terminal bounds, a missing endpoint and an invalid witness.
example : chain 96 108 [(108, 15000)] = true := by decide +kernel
example : chain 96 108 [(108, 15001)] = false := by decide +kernel
example : chain 96 109 [(108, 15000)] = false := by decide +kernel
example : chain 96 96 [(96, 15000)] = false := by decide +kernel
example : chain 4972968 5000000 [(5000000, 56601802276018)] = true := by decide +kernel
example : chain 4972968 5000001 [(5000001, 56601802276018)] = false := by decide +kernel
example : acceptEarlier 97 0 = false := by decide +kernel

-- A correct product, an incorrect one, a composite base and a repeated prime.
example : certified 192 [(2,6),(3,1)] = true := by decide +kernel
example : certified 192 [(2,5),(3,1)] = false := by decide +kernel
example : certified 192 [(4,3),(3,1)] = false := by decide +kernel
example : certified 192 [(2,5),(2,1),(3,1)] = false := by decide +kernel

-- Equality must fail, while the next larger integer succeeds.
example : refined 189 55475 = false := by decide +kernel
example : refined 189 55476 = true := by decide +kernel
example : refined 315 155481 = false := by decide +kernel
example : refined 315 155482 = true := by decide +kernel

-- Corrupt a slot in each of the three packed tables.
example : checkSlot 1 (bits1+1) 0 = false := by decide +kernel
example : checkSlot 5 (bits5+16777216) 1 = false := by decide +kernel
example : checkSlot 13 (bits13+(1 <<< (24*1024))) 1024 = false := by decide +kernel
