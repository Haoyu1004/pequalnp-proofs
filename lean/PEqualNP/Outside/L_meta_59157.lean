import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59157

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_59157

theorem PEqualNP.Outside.L_meta_59157 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491324 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59157.witness, ?_, by decide, ?_⟩
  · intro gate member
    simp only [PEqualNP.Outside.L_meta_59157.witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst gate <;> simp
  · decide +kernel
