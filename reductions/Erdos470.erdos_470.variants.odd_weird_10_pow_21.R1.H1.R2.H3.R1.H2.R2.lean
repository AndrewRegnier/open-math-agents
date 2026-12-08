import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1

/-! Separate large powers of three and the exponent-one case at late second primes. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 22 ≤ n.factorization 3 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → n.factorization 3 = 1 →
    ¬ 5 ∣ n → ¬ 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → n.factorization 3 = 1 →
    (5 ∣ n ∨ 7 ∣ n) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H2 := by
  intro hlarge hlate hearly hmid n hn ho ha hp h3 hc
  by_cases h22 : 22 ≤ n.factorization 3
  · exact hlarge n hn ho ha hp h3 hc h22
  by_cases he : n.factorization 3 = 1
  · by_cases hs : 5 ∣ n ∨ 7 ∣ n
    · exact hearly n hn ho ha hp h3 hc he hs
    · exact hlate n hn ho ha hp h3 hc he (fun h => hs (.inl h)) (fun h => hs (.inr h))
  · have hpos := (by decide : Nat.Prime 3).factorization_pos_of_dvd ho.pos.ne' h3
    exact hmid n hn ho ha hp h3 hc (by omega) (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2
