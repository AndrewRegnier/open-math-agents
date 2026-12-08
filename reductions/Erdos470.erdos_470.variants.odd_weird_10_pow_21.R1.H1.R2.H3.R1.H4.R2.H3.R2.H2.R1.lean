import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 441 1145 5 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1151 5 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2.H2 := by
  intro hband htail xs ys hm hp n hlt hw hproper
  cases ys with
  | nil => have hl := hm.2.2; simp at hl
  | cons y ys =>
    obtain ⟨hs, ht, hl⟩ := hm
    by_cases hsmall : y.1 < 1145
    · exact hband xs (y :: ys) (Or.inr (by simpa using hsmall)) ⟨hs, ht, hl⟩ hp hlt hw hproper
    · obtain ⟨_, h2, hprime, hodd, he, hrest⟩ := ht
      have hlarge : 1151 ≤ y.1 := by
        by_contra! h
        obtain ⟨k, hk⟩ := hodd
        have hgap : y.1 = 1145 ∨ y.1 = 1147 ∨ y.1 = 1149 := by omega
        rcases hgap with hq | hq | hq
        · have hfactor : 5 ∣ (1145 : ℕ) := ⟨229, rfl⟩
          rcases (Nat.dvd_prime (hq ▸ hprime)).mp hfactor with hh | hh <;> omega
        · have hfactor : 31 ∣ (1147 : ℕ) := ⟨37, rfl⟩
          rcases (Nat.dvd_prime (hq ▸ hprime)).mp hfactor with hh | hh <;> omega
        · have hfactor : 3 ∣ (1149 : ℕ) := ⟨383, rfl⟩
          rcases (Nat.dvd_prime (hq ▸ hprime)).mp hfactor with hh | hh <;> omega
      exact htail xs (y :: ys)
        ⟨hs, ⟨hlarge, h2, hprime, hodd, he, hrest⟩, hl⟩ hp hlt hw hproper


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1
