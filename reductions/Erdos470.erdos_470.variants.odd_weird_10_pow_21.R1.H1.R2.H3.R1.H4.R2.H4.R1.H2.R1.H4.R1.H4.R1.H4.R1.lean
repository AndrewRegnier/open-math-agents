import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 14 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 12 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 11 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 3 → n.factorization 3 < 10 → ¬ 5 ∣ n → 7 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro hv14 hv12 hv11 hrest n hn ho ha hp h3 hc hlo hhi h13 h10 h5 h7
  by_cases he14 : n.factorization 3 = 14
  · exact hv14 n hn ho ha hp h3 hc h5 h7 he14
  by_cases he12 : n.factorization 3 = 12
  · exact hv12 n hn ho ha hp h3 hc h5 h7 he12
  by_cases he11 : n.factorization 3 = 11
  · exact hv11 n hn ho ha hp h3 hc h5 h7 he11
  exact hrest n hn ho ha hp h3 hc hlo (by omega) h5 h7

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
