import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1

/-! Separate the two remaining small second primes. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 3 →
    n.factorization 3 < 22 → ¬ 5 ∣ n → ¬ 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1.H3 := by
  intro heleven hthirteen n hn ho ha hp h3 hc hlo hhi h5 h7 hs
  by_cases h11 : 11 ∣ n
  · exact heleven n hn ho ha hp h3 hc hlo hhi h5 h7 h11
  · obtain ⟨p, hm, hd⟩ := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (h11 hd).elim
    · exact hthirteen n hn ho ha hp h3 hc hlo hhi h5 h7 h11 hd

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1
