import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 3 ≤ n.factorization 5 → n.factorization 7 = 2 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → ¬ (3 ≤ n.factorization 5 ∧ n.factorization 7 = 2) → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1.H3 := by
  intro hband hrest n hn ho ha hp h3 hc he h5 h7 h11
  by_cases hv : 3 ≤ n.factorization 5 ∧ n.factorization 7 = 2
  · exact hband n hn ho ha hp h3 hc he h5 h7 h11 hv.1 hv.2
  · exact hrest n hn ho ha hp h3 hc he h5 h7 h11 hv


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2
