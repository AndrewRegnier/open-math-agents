import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2

/-! Split support seven by the presence of five and seven. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → n.factorization 3 = 1 →
    ¬ 5 ∣ n → 7 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → n.factorization 3 = 1 →
    5 ∣ n → ¬ 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2.H3 := by
  intro hno5 hno7 hboth n hn ho ha hp h3 hc he hs
  by_cases h5 : 5 ∣ n
  · by_cases h7 : 7 ∣ n
    · exact hboth n hn ho ha hp h3 hc he h5 h7
    · exact hno7 n hn ho ha hp h3 hc he h5 h7
  · exact hno5 n hn ho ha hp h3 hc he h5 (hs.resolve_left h5)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1
