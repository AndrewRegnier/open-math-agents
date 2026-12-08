import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → n.factorization 3 = 1 →
    ¬ 5 ∣ n → 7 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → n.factorization 3 = 1 →
    5 ∣ n → ¬ 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3.H3 := by
  intro hseven hfive hboth n hn ho ha hp h3 hc he h57 h1155
  by_cases h5 : 5 ∣ n
  · by_cases h7 : 7 ∣ n
    · have hno11 : ¬ 11 ∣ n := by
        intro h11
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
        have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7
        exact h1155 ((by decide : Nat.Coprime 105 11).mul_dvd_of_dvd_of_dvd h105 h11)
      exact hboth n hn ho ha hp h3 hc he h5 h7 hno11
    · exact hfive n hn ho ha hp h3 hc he h5 h7
  · exact hseven n hn ho ha hp h3 hc he h5 (h57.resolve_left h5)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1
