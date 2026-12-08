import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → ¬ 5 ∣ n → 7 ∣ n → 11 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → ¬ 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → ¬ 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 17 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro hcase1 hcase2 hcase3 n hn ho ha hp h3 hc h9 h5 h7 hsmall
  by_cases h11 : 11 ∣ n
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 h11
  by_cases h13 : 13 ∣ n
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h11 h13
  exact hcase3 n hn ho ha hp h3 hc h9 h5 h7 h11 h13
    ((hsmall.resolve_left h11).resolve_left h13)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1
