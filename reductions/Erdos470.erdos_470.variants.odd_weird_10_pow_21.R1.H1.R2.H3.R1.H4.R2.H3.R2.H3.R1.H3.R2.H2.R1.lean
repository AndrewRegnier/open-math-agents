import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 2 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 3 ≤ n.factorization 5 → n.factorization 7 = 1 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →
    5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 3 ≤ n.factorization 5 → 3 ≤ n.factorization 7 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2.H2 := by
  intro hv51 hv52 hv71 hv73 n hn ho ha hp h3 hc he h5 h7 h11 hnot
  have h5pos : 1 ≤ n.factorization 5 :=
    (by decide : Nat.Prime 5).factorization_pos_of_dvd ho.pos.ne' h5
  have h7pos : 1 ≤ n.factorization 7 :=
    (by decide : Nat.Prime 7).factorization_pos_of_dvd ho.pos.ne' h7
  by_cases h5_1 : n.factorization 5 = 1
  · exact hv51 n hn ho ha hp h3 hc he h5 h7 h11 h5_1
  by_cases h5_2 : n.factorization 5 = 2
  · exact hv52 n hn ho ha hp h3 hc he h5 h7 h11 h5_2
  have h5ge3 : 3 ≤ n.factorization 5 := by omega
  by_cases h7_1 : n.factorization 7 = 1
  · exact hv71 n hn ho ha hp h3 hc he h5 h7 h11 h5ge3 h7_1
  have h7ne2 : n.factorization 7 ≠ 2 := fun h => hnot ⟨h5ge3, h⟩
  have h7ge3 : 3 ≤ n.factorization 7 := by omega
  exact hv73 n hn ho ha hp h3 hc he h5 h7 h11 h5ge3 h7ge3

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1
