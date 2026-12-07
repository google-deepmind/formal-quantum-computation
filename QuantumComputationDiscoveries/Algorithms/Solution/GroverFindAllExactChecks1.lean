/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactDefs

/-!
# Pure-Kernel `decide +kernel` Leaf Module 1/6: trees, rows `U[0]`, partitions, concavity, monotonicity, chunk lengths, `121` ratio cells

Zero-Mathlib parallel leaf module (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`;
`decide +kernel` is checked by the kernel alone, no `Lean.ofReduceBool`).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

/-- All `11` `UTree`s are complete depth-10 trees (`2^10 = 1024` leaves each). -/
theorem all_trees_complete : ∀ mi : Fin 11, (rowTreeOf mi).tree.isComplete 10 = true := by decide +kernel

/-- All `11` rows start at `U[0] = 0`. -/
theorem all_rows_u0_zero : ∀ mi : Fin 11, (rowTreeOf mi).getU 0 = 0 := by decide +kernel

theorem partition_sums_exact : checkPartitionSums = true := by decide +kernel

/-- All `11 × 1,023 = 11,253` concavity inequalities verified in pure kernel (`O(N)` per row). -/
theorem row_concave_0  : checkConcaveList rowTree_1.toList1025 = true := by decide +kernel

theorem row_concave_1  : checkConcaveList rowTree_2.toList1025 = true := by decide +kernel

theorem row_concave_2  : checkConcaveList rowTree_4.toList1025 = true := by decide +kernel

theorem row_concave_3  : checkConcaveList rowTree_8.toList1025 = true := by decide +kernel

theorem row_concave_4  : checkConcaveList rowTree_16.toList1025 = true := by decide +kernel

theorem row_concave_5  : checkConcaveList rowTree_32.toList1025 = true := by decide +kernel

theorem row_concave_6  : checkConcaveList rowTree_64.toList1025 = true := by decide +kernel

theorem row_concave_7  : checkConcaveList rowTree_128.toList1025 = true := by decide +kernel

theorem row_concave_8  : checkConcaveList rowTree_256.toList1025 = true := by decide +kernel

theorem row_concave_9  : checkConcaveList rowTree_512.toList1025 = true := by decide +kernel

theorem row_concave_10 : checkConcaveList rowTree_1024.toList1025 = true := by decide +kernel

/-- All `11 × 1,024 = 11,264` monotonicity inequalities verified in pure kernel (`O(N)` per row). -/
theorem row_mono_0  : checkMonotoneList rowTree_1.toList1025 = true := by decide +kernel

theorem row_mono_1  : checkMonotoneList rowTree_2.toList1025 = true := by decide +kernel

theorem row_mono_2  : checkMonotoneList rowTree_4.toList1025 = true := by decide +kernel

theorem row_mono_3  : checkMonotoneList rowTree_8.toList1025 = true := by decide +kernel

theorem row_mono_4  : checkMonotoneList rowTree_16.toList1025 = true := by decide +kernel

theorem row_mono_5  : checkMonotoneList rowTree_32.toList1025 = true := by decide +kernel

theorem row_mono_6  : checkMonotoneList rowTree_64.toList1025 = true := by decide +kernel

theorem row_mono_7  : checkMonotoneList rowTree_128.toList1025 = true := by decide +kernel

theorem row_mono_8  : checkMonotoneList rowTree_256.toList1025 = true := by decide +kernel

theorem row_mono_9  : checkMonotoneList rowTree_512.toList1025 = true := by decide +kernel

theorem row_mono_10 : checkMonotoneList rowTree_1024.toList1025 = true := by decide +kernel

/-- All `88` policy chunks have exact length `128`. -/
theorem all_chunks_len_128 : ∀ (mi : Fin 11) (ch : Fin 8), (policyChunk mi ch).length = 128 := by
  decide +kernel

/-- Pure-kernel check that ALL `121 / 121` cells clear `relCostBps - 14` (leaving `+14 bp` finite-`n` pad!). -/
theorem all_121_relCostBps_nat :
    ∀ (mi ki : Fin 11),
      14 ≤ relCostBps mi ki ∧
      (rowTreeOf mi).getU (gridVal ki) * 40000000000000 ≤
        (relCostBps mi ki - 14) * 3141592 * hSqrtLoTable ki := by
  decide +kernel

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
