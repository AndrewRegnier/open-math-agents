import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.factorization 7 ≤ 7 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 2 → n.factorization 7 ≤ 4 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 3 ≤ n.factorization 5 ∧ n.factorization 5 ≤ 4 → n.factorization 7 ≤ 2 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 5 ≤ n.factorization 5 ∧ n.factorization 5 ≤ 7 → n.factorization 7 = 1 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hcase1 hcase2 hcase3 hcase4 n hn ho ha hp h3 hc h9 h5 h7 hrough hlow
  have h11 : ¬ 11 ∣ n := by simpa using hrough
  have p5 : (5 : ℕ).Prime := by decide
  have p7 : (7 : ℕ).Prime := by decide
  have hpos5 := p5.factorization_pos_of_dvd ho.pos.ne' h5
  have hpos7 := p7.factorization_pos_of_dvd ho.pos.ne' h7
  have hd5 {e : ℕ} (h : e ≤ n.factorization 5) : 5 ^ e ∣ n :=
    (p5.pow_dvd_iff_le_factorization ho.pos.ne').mpr h
  have hd7 {e : ℕ} (h : e ≤ n.factorization 7) : 7 ^ e ∣ n :=
    (p7.pow_dvd_iff_le_factorization ho.pos.ne').mpr h
  have hcap5 : ¬ 8 ≤ n.factorization 5 := fun h => hlow (Or.inr (Or.inr (Or.inr (Or.inr (hd5 h)))))
  have hcap7 : ¬ 8 ≤ n.factorization 7 := fun h => hlow (Or.inl (hd7 h))
  by_cases he5 : n.factorization 5 = 1
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 h11 he5 (by omega)
  by_cases he5' : n.factorization 5 = 2
  · have ht : ¬ 5 ≤ n.factorization 7 := fun h => hlow (Or.inr (Or.inl ⟨hd5 he5'.ge, hd7 h⟩))
    exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h11 he5' (by omega)
  by_cases he5'' : 5 ≤ n.factorization 5
  · have ht : ¬ 2 ≤ n.factorization 7 := fun h =>
      hlow (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd5 he5'', hd7 h⟩))))
    exact hcase4 n hn ho ha hp h3 hc h9 h5 h7 h11 (by omega) (by omega)
  · have hlo : 3 ≤ n.factorization 5 := by omega
    have ht : ¬ 3 ≤ n.factorization 7 := fun h =>
      hlow (Or.inr (Or.inr (Or.inl ⟨hd5 hlo, hd7 h⟩)))
    exact hcase3 n hn ho ha hp h3 hc h9 h5 h7 h11 (by omega) (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
