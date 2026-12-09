import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2

/-! Separate the largest remaining valuations at three when five divides and seven does not. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    18 ≤ n.factorization 3 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    2 ≤ n.factorization 3 → n.factorization 3 < 18 → n.factorization 3 % 4 ≠ 3 →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2.H2 := by
  intro hhigh hlow n hn ho ha hp h3 hc h5 hlo hhi hmod h7
  by_cases h18 : 18 ≤ n.factorization 3
  · exact hhigh n hn ho ha hp h3 hc h5 h7 h18
  · exact hlow n hn ho ha hp h3 hc h5 h7 hlo (by omega) hmod

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1
