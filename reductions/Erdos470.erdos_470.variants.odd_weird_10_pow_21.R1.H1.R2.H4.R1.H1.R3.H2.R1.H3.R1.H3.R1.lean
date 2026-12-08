import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1

/-! Separate the inputs with a prime divisor between five and twenty-one. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n → (¬ 7 ∣ n ∧ ¬ 11 ∣ n ∧ ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ 19 ∣ n) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n → (7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n) → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1.H3 := by
  intro h₁ h₂ n hn ho ha hp h3 hc h9 hh h5
  by_cases hs : 7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n
  · exact h₂ n hn ho ha hp h3 hc h9 hh h5 hs
  · exact h₁ n hn ho ha hp h3 hc h9 hh h5 (by tauto)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1
