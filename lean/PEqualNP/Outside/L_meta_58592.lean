import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58592

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [8, 17]⟩,
    ⟨.or, [6, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58592

theorem PEqualNP.Outside.L_meta_58592 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344499 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58592.witness, ?_, by decide, ?_⟩
  · intro gate member
    simp only [PEqualNP.Outside.L_meta_58592.witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst gate <;> simp
  · decide +kernel
