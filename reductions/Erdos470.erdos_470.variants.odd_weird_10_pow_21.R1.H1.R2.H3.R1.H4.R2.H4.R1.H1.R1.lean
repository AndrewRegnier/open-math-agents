import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1

/-! Separate the valuations where five divides the divisor sum of the power of three. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → n.factorization 3 = 3 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → (n.factorization 3 = 7 ∨ n.factorization 3 = 11) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → (n.factorization 3 = 15 ∨ n.factorization 3 = 19) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → n.factorization 3 % 4 ≠ 3 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1.H1 := by
  intro h3only h7h11 h15h19 hrest n hn ho ha hp h3 hc hlo hhi h5
  by_cases hmod : n.factorization 3 % 4 = 3
  · have hs : n.factorization 3 = 3 ∨
        (n.factorization 3 = 7 ∨ n.factorization 3 = 11) ∨
        (n.factorization 3 = 15 ∨ n.factorization 3 = 19) := by omega
    rcases hs with he | he | he
    · exact h3only n hn ho ha hp h3 hc h5 he
    · exact h7h11 n hn ho ha hp h3 hc h5 he
    · exact h15h19 n hn ho ha hp h3 hc h5 he
  · exact hrest n hn ho ha hp h3 hc h5 hlo hhi hmod

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1
