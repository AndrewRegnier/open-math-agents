import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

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
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 107 308 5 (10 ^ 21)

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
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 309 5 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro hband htail xs ys hm hp n hlt hw hproper
  cases ys with
  | nil => have hl := hm.2.2; simp at hl
  | cons y ys =>
    obtain ⟨hs, ht, hl⟩ := hm
    obtain ⟨hlo, _, hpprime, hodd, he, hrest⟩ := ht
    have hlo' : 105 ≤ y.1 := hlo
    by_cases hcut : y.1 < 309
    · have h107 : 107 ≤ y.1 := by
        by_contra! h
        have hcases : y.1 = 105 ∨ y.1 = 106 := by omega
        rcases hcases with heq | heq
        · have hfactor : 5 ∣ (105 : ℕ) := ⟨21, rfl⟩
          rcases (Nat.dvd_prime (heq ▸ hpprime)).mp hfactor with hbad | hbad <;> omega
        · have hfactor : 2 ∣ (106 : ℕ) := ⟨53, rfl⟩
          rcases (Nat.dvd_prime (heq ▸ hpprime)).mp hfactor with hbad | hbad <;> omega
      have h308 : y.1 < 308 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact hband xs (y :: ys) (Or.inr (by simpa using h308))
        ⟨hs, ⟨h107, by omega, hpprime, hodd, he, hrest⟩, hl⟩ hp hlt hw hproper
    · have h309 : 309 ≤ y.1 := Nat.le_of_not_gt hcut
      exact htail xs (y :: ys)
        ⟨hs, ⟨h309, by omega, hpprime, hodd, he, hrest⟩, hl⟩ hp hlt hw hproper


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
