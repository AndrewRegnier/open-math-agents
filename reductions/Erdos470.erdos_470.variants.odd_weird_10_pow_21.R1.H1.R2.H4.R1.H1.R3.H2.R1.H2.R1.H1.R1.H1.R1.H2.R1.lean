import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1

/-! Partition the remaining 105 sector using sufficient valuations at 5 and 7. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 11 ∣ n) → ((5764801 ∣ n) ∨ (25 ∣ n ∧ 16807 ∣ n) ∨ (125 ∣ n ∧ 343 ∣ n) ∨ (3125 ∣ n ∧ 49 ∣ n) ∨ (390625 ∣ n)) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 11 ∣ n) → ¬ ((5764801 ∣ n) ∨ (25 ∣ n ∧ 16807 ∣ n) ∨ (125 ∣ n ∧ 343 ∣ n) ∨ (3125 ∣ n ∧ 49 ∣ n) ∨ (390625 ∣ n)) → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hcase1 hcase2 n hn ho ha hp h3 hc h9 h5 h7 hf
  by_cases hraised : (5764801 ∣ n) ∨ (25 ∣ n ∧ 16807 ∣ n) ∨ (125 ∣ n ∧ 343 ∣ n) ∨ (3125 ∣ n ∧ 49 ∣ n) ∨ (390625 ∣ n)
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 hf hraised
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 hf hraised

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
