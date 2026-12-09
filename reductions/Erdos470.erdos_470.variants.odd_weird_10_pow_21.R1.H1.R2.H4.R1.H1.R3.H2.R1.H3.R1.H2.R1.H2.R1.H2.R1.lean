import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1

/-! Split the four remaining valuations at three. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 2 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 3 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 4 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n →
    5 ∣ n → ¬ 7 ∣ n → ¬ 2187 ∣ n → ¬ 729 ∣ n → n.factorization 3 = 5 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro he2 he3 he4 he5 n hn ho ha hp h3 hc h9 hcap h5 h7 h7cap h6cap
  have hprime : (3 : ℕ).Prime := by decide
  have hlo : 2 ≤ n.factorization 3 := (hprime.pow_dvd_iff_le_factorization ho.pos.ne').mp h9
  have hhi : ¬ 6 ≤ n.factorization 3 := fun h =>
    h6cap ((hprime.pow_dvd_iff_le_factorization ho.pos.ne').mpr h)
  have hcases : n.factorization 3 = 2 ∨ n.factorization 3 = 3 ∨
      n.factorization 3 = 4 ∨ n.factorization 3 = 5 := by omega
  rcases hcases with h | h | h | h
  · exact he2 n hn ho ha hp h3 hc h9 hcap h5 h7 h7cap h6cap h
  · exact he3 n hn ho ha hp h3 hc h9 hcap h5 h7 h7cap h6cap h
  · exact he4 n hn ho ha hp h3 hc h9 hcap h5 h7 h7cap h6cap h
  · exact he5 n hn ho ha hp h3 hc h9 hcap h5 h7 h7cap h6cap h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
