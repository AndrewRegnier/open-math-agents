import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → ¬ 7 ∣ n → 18 ≤ n.factorization 3 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → 2 ≤ n.factorization 3 → n.factorization 3 < 18 →
    n.factorization 3 % 4 ≠ 3 → ¬ 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → 2 ≤ n.factorization 3 → n.factorization 3 < 22 →
    n.factorization 3 % 4 ≠ 3 → 7 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1.H4 := by
  intro hhigh hlow hanchor n hn ho ha hp h3 hc h5 hlo hhi hmod
  by_cases h7 : 7 ∣ n
  · exact hanchor n hn ho ha hp h3 hc h5 hlo hhi hmod h7
  by_cases h18 : 18 ≤ n.factorization 3
  · exact hhigh n hn ho ha hp h3 hc h5 h7 h18
  · exact hlow n hn ho ha hp h3 hc h5 hlo (by omega) hmod h7


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1
