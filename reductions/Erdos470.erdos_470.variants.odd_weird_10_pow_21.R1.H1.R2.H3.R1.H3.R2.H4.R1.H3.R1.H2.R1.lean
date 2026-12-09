import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1

/-! Check whether seventeen is the third prime. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → ¬ 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → 17 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → ¬ 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → ¬ 17 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1.H2 := by
  intro hearly hlate n hn ho ha hp h3 hc hlo hhi h5 h7 h11 h13
  by_cases h17 : 17 ∣ n
  · exact hearly n hn ho ha hp h3 hc hlo hhi h5 h7 h11 h13 h17
  · exact hlate n hn ho ha hp h3 hc hlo hhi h5 h7 h11 h13 h17

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1
