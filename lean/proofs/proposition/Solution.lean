-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Words.Palindromes.GeneralizedPseudostandardPeriodicity

open D5.S1.Words.Palindromes
open D5.S1.Words.Palindromes.PseudopalindromicNormalization

theorem wishpool_solution : wishpool_target_prop := by
  intro A _ _ δ Θ u W hAntimorphism hGenerates hNormalized hSurjective
  let Θ' : ℕ → InvAntimorphism A := fun n =>
    ⟨Θ n, (hAntimorphism n).1, (hAntimorphism n).2⟩
  have hGenerates' : Generates δ Θ' u W := hGenerates
  have hNormalized' : IsNormalized u W := by
    intro m hm
    obtain ⟨θ, hFixed⟩ := hm
    exact hNormalized m ⟨θ.toFun, ⟨θ.map_append, θ.involutive⟩, hFixed⟩
  exact (GeneralizedPseudostandardPeriodicity.result A).2 δ Θ' u W
    hGenerates' hNormalized' hSurjective
