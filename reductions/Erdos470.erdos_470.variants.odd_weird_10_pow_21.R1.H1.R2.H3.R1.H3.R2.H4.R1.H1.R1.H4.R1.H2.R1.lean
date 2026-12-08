import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 17 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 16 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 14 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → 2 ≤ n.factorization 3 → n.factorization 3 < 14 →
    n.factorization 3 % 4 ≠ 3 → ¬ 7 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1.H2 := by
  intro hv17 hv16 hv14 hrest n hn ho ha hp h3 hc h5 hlo hhi hmod h7
  have hnot15 : n.factorization 3 ≠ 15 := fun he => hmod (by simp [he])
  have hcases : n.factorization 3 = 17 ∨ n.factorization 3 = 16 ∨
      n.factorization 3 = 14 ∨ n.factorization 3 < 14 := by omega
  rcases hcases with he | he | he | he
  · exact hv17 n hn ho ha hp h3 hc h5 h7 he
  · exact hv16 n hn ho ha hp h3 hc h5 h7 he
  · exact hv14 n hn ho ha hp h3 hc h5 h7 he
  · exact hrest n hn ho ha hp h3 hc h5 hlo he hmod h7


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1
