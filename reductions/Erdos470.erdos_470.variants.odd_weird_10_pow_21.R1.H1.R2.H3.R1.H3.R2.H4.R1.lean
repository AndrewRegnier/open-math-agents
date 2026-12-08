import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2

/-! Separate the first possible primes after three in the middle valuation range. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → 5 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    (∃ p ∈ ([11, 13] : List ℕ), p ∣ n) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    (∀ p ∈ ([11, 13] : List ℕ), ¬ p ∣ n) → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H4 := by
  intro hfive hseven hsmall hlate n hn ho ha hp h3 hc hlo hhi
  by_cases h5 : 5 ∣ n
  · exact hfive n hn ho ha hp h3 hc hlo hhi h5
  by_cases h7 : 7 ∣ n
  · exact hseven n hn ho ha hp h3 hc hlo hhi h5 h7
  by_cases hs : ∃ p ∈ ([11, 13] : List ℕ), p ∣ n
  · exact hsmall n hn ho ha hp h3 hc hlo hhi h5 h7 hs
  · exact hlate n hn ho ha hp h3 hc hlo hhi h5 h7 (fun p hm hd => hs ⟨p, hm, hd⟩)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1
