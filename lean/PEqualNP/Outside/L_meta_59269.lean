import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59269

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [11, 17]⟩,
    ⟨.and, [9, 18]⟩,
    ⟨.or, [8, 19]⟩,
    ⟨.or, [7, 20]⟩,
    ⟨.or, [6, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_59269

theorem PEqualNP.Outside.L_meta_59269 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374578 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59269.witness, ?_, by decide, ?_⟩
  · intro gate member
    simp only [PEqualNP.Outside.L_meta_59269.witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst gate <;> simp
  · decide +kernel
