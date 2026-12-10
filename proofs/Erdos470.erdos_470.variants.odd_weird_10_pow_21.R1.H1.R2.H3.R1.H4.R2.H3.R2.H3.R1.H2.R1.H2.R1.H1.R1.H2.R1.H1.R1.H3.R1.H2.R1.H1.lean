import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems
namespace OddWeirdSubproblems
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 236 0x2eb018e280402025a3f01fb64380e02010e12000801e501b1048d01bb029602f9470c16020d00065001d903da1c410402038610193801a101d90c00000002dd4e4d65325b3f06e20a1f00052b013601b902a803dd01ed161a01080d000b470105d8130201ca01a102a001e537010e0005580101f701b90c6402e9060305c6240f150f00055a0101b4120c03133f481003e1540b31018f019001011000000018000a0a010a40010836016b02ed137904d7114e3148010a00000002d301c00629029c03029f05fb02e81c01010c2300070e01010302000a160104040200080601010800810400110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 253 0x1802ef220a0202332e1001a701f82e01020e12000760010401a501d102c82d0281193e36020101100005019001db47032e03bb3704030800000062723c4e710280130e080000002a028401c87601a62302a6010800000001c2282a20320225018201db7f01010c3a0017019c0102cc01d30118024601ca01a0602e01020c1100077e0101dd05837801af423a0c038e23010a000000343a03cb01d6022d1e01c9136503d2030c000000038701a60190034202a45302f475040a0000007401883272028b3b02e7039001020a48000d270106250103b401d501dd019303a710049d4701e30a0a12000d1b0104040200080c01010500810400110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 214 0x291a28500804021b474078090c0d00076701495301dd0201f005018b111c040a0000001d011801960901977011080000000189790185703001b36d09080000004f0382460202a101810b0301a3360a0000006801b201b302017123470190485301860c000000232a02d1541601cf02ef050860000929014401ea7205018709028b03a124010a00000001e716027a01890f6d2501fc310a0021001657010e2805e004020201f501bb01902f01a94701010e00000001030081010800811f00080a010710010801000e1001010600810400150101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 316 0x1872e01bb1f18114f010800000001a718180c022d235a5818000701c7010501cd01b001b34402085c5601b01830355a01010e0000001a038c36242502a03901e61f0006019b0101c60803e12101c05748182a04020e000513010801e12302c901b2250b3d420303010c10000701010a018101643d03d2066c6e56018301ad0280125b0c000000023c019401ba02dd03714c02e23001a82400052c01019701d0231349029001d6325e010a0f00093101106601e62301d301c9450b04fd6a026d0c000000100c04ac270a01be068201bf01010a2300051601080101086201085401000003ba412e01c90404d401b02830010a0000001201be03a40e26080c01b603d302c301010c0000004401c34818060376462401d36c01b2190d48230101123f0009190101070200060c01040400000108008108000f0101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block2 (.nil))
      15 171 0x7b02bb0a04da090303ab02020c00055c017405d53d1a02c7080c02e830190a0000005503e4048a0c06040294019f018f01d80282130b4701012800065c013f048401c301d71b2705d103af01060a10000d018201210706a76c03f07901f7204c010a0e0015480102c905be24180802020702bf01af02a3483901994c0310170005100104a406f603b21b028e13060b000b22010808010510010801000e1001010300810400130101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 343 0x3d01dd480301d34701dd6060233d0e0005360111023902963c03bd4b0189040c00054a017a3d1a028d0205b008190800000002e802a301af161245028501c102c301cf09010c0000000a02d601f002c55418018a7201ef0d0a00000057048e13242e038901c56101bf45000501f4011701ab53049003a50b0101080c000b1801070f018b313d6c04cd7604090a00000f000e6f01bd4902a101d25e0101903030310a00000002d73e60307c391902d21a070a00000001ec49018f02f801fc01a7039901d642090a0000002b175b0291018b72038601c0602721190c4700071a0102ea0c0601c02b217a325e3060480c0b010110000015000c5a01bb465701cf24180801dc4b45341448018e010210000000019911059a03af1b01a2018b01f936130a0000002a200587696001b401be038f0838000716011201ef02be1e1102d903d82424010a0f000b0f010108008104000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 334 0x5624038e2e1502bc3001bf02010d00056e01f701b373024f01c101a201873914040f00050198010781060a01f32101831c01ce02c7070a000000029404fd4e0c0702c93802a40c20000511013a06d801812907060205f224010d0006028e011001e8014c2504d62303b5034102e503020d000501b101fb3201b102ac01e8019602dd4948010a000000181004021e01962701a7191b5c306854040110000000039c018210019542420303df02f80903010c3b000b01bb0152039c019024120c044d02e501904845022e3f120c040102140000005c01c404e7525703029203eb1e48028e130c000000018b01b2029c7301a002ea2311083f000749010404000004000e360106351406e202a02a1102b302c1040a00000001b801f105c501d2230c1703081f000b2a011028011e02ad37019e6c3a0781028d3c0d0a00000012000806010108008104000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block5 (.nil))
      14 130 0x101e901921602c505f401d0090800000002b44101835e01c001d8300c08046503db01d801d87807050a010214000000039604be485a049001bf271001b4250a40000f4e01614902a31b02b8070102c801d85b7d6c6c010e13000730010c1a010d643106bf01ac470101080b000610010801000e1001010700810400150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 291 0x2df3010040101021b34704b5e48484801100000002a1803ad240296425a0191080000001144018701ab770501c950023000053b01682d122a6a018502c030080b000c01f201883902b101021002b30302a02301010c00000012019b430d5a05af1301cc0c1f00056b010c61048a0301b41c060243028166070f000a01ae015101c70901bb01a26c1b1206031d02921501a201a27e2401990602010116000000028001a74a07ca243d050708000000010732000e0184010294020301a54f02a202871504010a00000004936e01994101d71302b026466a0121000542011605bf019902a62a01d209080c000c1801078502fe04ba039d39623f6d080d000b1a0104e35a6a2f0603070d203b06dc020c00000012000c10010108008104000b0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 384 0x2c02023901b90802a00a1a01010d0005120117704c40040201ed0677028a16010e000502ce01b401ea1e59028638047003ae02bd61130c0000000788101201f302a001d02504a801fe490a00000004a90102d902e40b018a03d1030836000d01eb010901c40103d53d01ae03d801e220290800000001a22c3402f97218060401e0646e01904801d6010210000000018c4503b9253023049d7f3b070a0000004e0296018e01970301d45d03fb30019018310c4c000b6c0104a319018f42040202f62001ac01d647020c0000004701d903f201bc06614203030b08b63c03010e00000001ba01ad01d702f2080203fa0e01ca300190310c00000006b25a01c404c0057a7101b907310a00000005ae04915c018a02991d03110861000c1b01b903de01bb05d17301f41b2c01010a000011001551011201da01cd4701db01820d0402c601d802c46d0c0000000187465c311432029e01b102cb2422030c000000029f2901e53003032b4f2703de02cd010c3c00090d01010800810400090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block8 (.nil))
      11 230 0x6101fd02019f3c241e3a080b000573012052426501f32f642d080000007701de431d2a3e221008190a000000028112290b3b0201f618594306290005120119111f01d2665d01c0594f160c000601aa0102f201f038065008040401b002a768021000074b010c45019a0d4f0201930201bc131e010a00000001ea30180c080202480112432230303018160101011400000003c12b140203013e11029c2501b337000d4b0101d27b04019a4908020201b51f01d00804010e0000002c4c0102df33300601b803c1110124000b1a01049c01eb091401882567019c211902010c1100120101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block10 (.cons rankNineBridge3FiveOnlycomponent_99Block9 (.nil)))
      13 149 0x2a1011c0202021f1602c9310a00000001b36919192101f41c11080000002f1901bb025c47292630018808010c0000002812692d018f3001fa7624040c0d0c00000071018609028e2a55018813064e000510010e0292230d01022302cd10010a0000003002a401be7e1f180502081b000b0101070a01060100080a010108008104000e0101060b0104045304010500050101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 231 0x21d0c01f70a0210241e0101010c0e000701800102f61d5f11018903bc1803080000001203ae019b02222e04bc204401950a00000002e801ec0f019502026102029d018f314947310e00000002c1650101d10301da03b13e306b0a00000001e702836a24021d5803f734250a020c5a000b018b011218039d0c060401c6019801b43001be0101010e1400060c010f2201029f028303f62202b0028f01dc01a901bf010a130009440104040003000504010404090003d102dd2d01ab240e0a08021302bc01f301d20602a03c08020102142000060a01080100080a01010700810400130101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 227 0x1b3681d047e01bd220101010a0d000801af01ac0738302804020c01e64d172804010e00000001c0111112018d2f121c0382010a0000003d435301d924120906031f02c90101ce0603011000000060063770520c0202cc372d30010c00000001bd072101a5029001e21057000533010001000d4201056801c201b7024c4802e9143306018b0a00000002897202b701a8153818010800000001b303ac557b01f6029802b7150c040a30000b4901040400000102c302ef1704b43f3818546d0a0000001502cb7f02b31402a8019002f125130a2500150e01010800810400110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block13 (.cons rankNineBridge3FiveOnlycomponent_99Block12 (.nil)))
      16 324 0x49e3b0d0a1901bb0185048301904503010c00130006730101b603c601b2240201e101fc01ab01d00911000501c401b601ed01db3502b0019301a7028802a0029e02130005260101040200063b01072d01f903b00f02d201b802c6029e02a63502d0011200050199015703ce02a66d019702fc019449080e000801d401060081000004040908000d01cf0167023301e6633001b501a302fc010805650203000004040000630202cd2804026b61180806302c342f020e05610203000000005f02000004045e04023c0006430104044b040100007d02c0354501ce0901a66b2a010a00000001a205815b575f01d80c02b82a2553010c00000003a501c801de01f001982a572e02aa3b000917010291151f02c001a10302c74e03cd020a10000b1d0103ae01b53301fe4c039a02be064c17023e0c12000b0f010108008104000f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 295 0x71019e102f01d0413020100b00052d016b01d5622d1b407e7717030a0000005503019777731101d756081a000501cd0172485b01a14f470618010a000c01d0016401b84d693c6030310800000001a3472e022e16640180056b181a00051401190301f301866a1310019e02956c24010c11000b49010b573202814430180401904848010c0000003902cc01981e4601c10101c001a1380a22000a6a0102ab01cf361b12067301d4019609396c010e12000f018c0102ad253c02d502080a048c66061801c10c000000631a1001da02ff0604019601aa726c6c0701ad24011000000001db02c002823703a504bf5c046c6d3c000d3101ab029301df04ee2b530101080c000919015f3203c501af03f302b101a23636370a10000b0f010108008104000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 230 0xa028302a0011d3f131e01020a000000018d6171694516020e0a1a0005018a011301cc0b01870c06044b476001a81701100005018c01081103c401ca01df3d1e01d3080d001101be01327e02dc1c01b06c7e01d9080000001401fc01800d4824058201c21c01fc23020c21000b4a01087a01019c317c01ac2c02a00302e60800000001d002a16e03c702cf01dd1f2202010a0000004502a101fb2409062e02b501bb0102c41458010e370008010107200106330102af0201d902575f286301c00184063036010e00140008060101080081000000000404040409000404091100100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block16 (.nil))
      13 321 0x1b1260f02a906020103019e01e201c0010c000014000502a0014e01d901b345029c0198018e030800000001b001be051501d701058101d401d6072100054e01bf0d01846e32610402e9250d0a00000005d85a03380803e30502a90f0201010c0000006c01d90d0901aa060203b002a030000d77010301c92c53545e4801b40c010a0d000501a3010a5a0128018009029e01b83629058b52490a000000320702e1038d1006040204833d4878182424011000000001b301f02804023f0c0f03b876720404010e00000002d35901e97202a301ef039c01d801d8010a0000000054000a30018101ae4c03ae01ec019603954a0800000004c1044b01894203034c038a018801ba212702a10e2600091c01010800810400060f0104040404090004040909000c0101006702283c01973e22019748019f02010a05650203000000001900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block15 (.cons rankNineBridge3FiveOnlycomponent_99Block17 (.nil)))
      16 463 0x2e01ca01c00c08020449018b1835029d4801d90e0000000801bb1c01e001b1019206ed0948270005240115723966029801b804972904050a00000001e11601ca04d901e3453302a0181f00052a01020d01a201f908040201c50801e560019020110e000000029801841102aa026002a07e02820126001102eb010501c601010802000801b2016d021f174d01c723703004901a170a056b0203000001af3d02cb02021302854c6c01b90a0000001101c401c701865201c201e801c2100d0a0000004c031a018704500189300c060402ea01d8490e4e000951014101941e04bd746401d003050c000501a201039a02be04026b019c01bc24356d01d71e4e010e00000001d2506301a51402018a267f18049b010c00000003b30185556d560e06eb01083700091c010103008104000843010404090004040907000d01910169021f6b6e160165029f2f01010a0567027f1601d12804021701c9110101be0101010e056502052700086c01630401000058043c6b02407f5b08010a0000000a0c0b601502ac060000003e4743110c019a01840308000000021d01b4026218206010190a0000006801890a040a01915f310800000001851631022e417f302d040a55001401010004044f040100000800
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block18 (.nil))
      13 260 0x1e11f0c140d1d444a06030b000601990126028601240e12020902e13017020c00000001803801a04a47473f0c40052f1a0c00000003c501ba043e247306000000038f374c060301880c4702c50704190c00000005028f06020101c3441c0b01f20b1701010e55000f7f01797b0101f901a2142004240b000552012d01875f01c94809060301d86c6901dc0c0000007a090186536570573b1e2b0a20000876018b01fa234e018d27254401cc0d0d000c2a0101e14902c54d1e105e01bb1b010a00000001a07601940d210391241d06020a1f0011410103ab01e94a1101900c044b4801b301950103f2010e001600080601010802000c0e01020700810400110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block1 (.cons rankNineBridge3FiveOnlycomponent_99Block4 (.cons rankNineBridge3FiveOnlycomponent_99Block3 (.nil))))
      17 200 0x3801985b019c0e631c02ad0186110a0f00075d014f2d01e9323c5e01b401f10b00067501560197028b080201c801ba7f1118180f00054d0104ec0805993402bd4306000000011101b10a6801db041600050f0129028b2d018b3403810601080c000801010b2f012c0802ac0246026104ce01991602010c00000003ad02fb01db04c501ea01bf194701010a00000027000840010638010108008104001032015102000004045004020000000043020110000612010106008101080081000004040c00170101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block0 (.cons rankNineBridge3FiveOnlycomponent_99Block20 (.cons rankNineBridge3FiveOnlycomponent_99Block19 (.cons rankNineBridge3FiveOnlycomponent_99Block14 (.cons rankNineBridge3FiveOnlycomponent_99Block11 (.cons rankNineBridge3FiveOnlycomponent_99Block7 (.cons rankNineBridge3FiveOnlycomponent_99Block6 (.nil))))))))
      26 201 0x1a211702a3018a68012f018f020d000557019b4b1d4420019101d01b040b0005460147018c0202172426018e0130533e0c0000006b01941d730198530531080000002c02c001800606427002c0019044042f00050191014401840102b4039a182b01c530010a00000001df0501cc1105f00402ca02081f001936014d02593f310f10080402021947402016420601021205020000010600810000000021001a3a016c22166603915d2d0708000000664d1f572c100c020202a957010c00000004042000190101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 246 0x1851c2501aa1e226101c80187010a00000042276919750d0b0402028e14401f020e22000901820108019901c001da01d004020201b4029d01f6019504150005280102b002b35d7b0e01b1058805080d0a0000004a05ab3c06040201d71a028402a52e1701010e00000001e04301f8029a03375d03af5701bc01f8360c00000001044000082e01081601010300810400070e01080100086901055b010600810108008107000e010106490149040100000650068a01c303bb0a01c019080000002101926f6304fd01816801080000000805e203e40702f83a2333420501010c34000b1501010700810000000004040a000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block22 (.nil))
      15 180 0x2c14003ae7202be0189084401d7050a0000004802bc01c72f01d80296019848019201d90a0000001301e10589780c420a33028c04f701cc380005140102bf3101c102dc01ca542f144d3018010c1100072c01029b0286018a4e1b150c060303019103af0c3f018d02a0300c0605010116000000010423000a26010b4201070081000005000838011232014303f002d809033105d43602e96d0a001000050e0106008103000a0801010800810400150101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 243 0x19601e92b020c6e01a86001c0010a0f000801be019101b5018302020192018e601779300f00054b016c049501ae047002c212403e5c01b2130c00000003c0067a1c018503d4029949080000006803d902a2320202f404029102b73200053301028006fe022e0192740b03c1756318010c11000d2d01029c03e5018102b001af01f404a81113100005310103f103a8018806e90849060b000b010108210100000a927505aa3f1202da400103010a1000050a010816010404000001060600060a010834010e32014b02490b621749013f1d03010a05490201eb0d204b50491701080547020500000108008124000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block24 (.nil))
      16 219 0x18f01b8537818018d01a401e330010a0011000701bf01c0754949513202dd01800f0b000579012b01cd5e563901b701b773312c04010c000000018302b67d6720019d6309038802a10a0000000e018403ed09380e04c001a809100a0000004d1901da4b3c180c06040203b060302d3331104b00092b016d038d7e2a04273c03912501b92e030c00000002e6070801f603a75b1101902f020a22000f540104040200082b010995018702fa018003b75c7c481f060a0000001300080a0104040000010806000c180102080200080a01010600810400150101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 292 0x1b018404a72b3e01f52c02c601c80808011100056a01f30168029e1a0498026001d8010d000501ba01a201ad01a3174601d4029802ad01c6130a0000005d05c326060302bf76756101d701220005470103ef01a62e02331104887a2a110a0e000d01f00164090292019c02b40203cf460903a40a030c00000001ca019f01d601db6304018402f42624038c010c0000004401bd03ba5d01830603b001d80502c00a000000553e3c058401ba6802a0018850490a4f00070101105d010304f2123601820c3102cb30050a000000028c01da7101aa01028d1004c2038a01b72200064b014d07dd241806030301ae028901895b7d4801a30b731016000601010b2a011228014b787d0a4e03d605ad2202010a00000010000806010108008104000f0101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 382 0x1002fe326801c202af092804110a000000029401f579174a490194018b481e000569016d0583019a018824602902ba596d0a00000009029801d502880c080202a201815701fc101446020110000000049e01d4660301ca019101fe5302a0043c000a019301048c68460185049101d3400b0005440102f00294220302d702bb028f2a01010f00066a010e01de017304903b326f018002f7453b0e0d000566019f06b722018b2a0d018349080000003901a701da01e403e10285460508000000049201e018060301e501e876496a44052302320005018401d203513d02d357180180018e030d000f52019c01941602891501ad04100206e10a00000001ed06bd420308018c01a903d30b01fb6a040c00002700073d01051f01e21e01b102f801c403c401a12604e4250a1100080101063e01d4044f0e01fc01c56c370a0197363501010e00000001081700052801080100083001052201d50202bc06780106c14301ef250a0000001100080601010100070801020700810400070101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 140 0x2404a30191575801a802c80368020a00000003ac01cd4a1f0504020f1b03f21102b1220006640103da4832066c01f10b4902c301d90a0f0009300129029d01e101df0701f50292600c6d0a1000064301e02603a102ac1e030365058f01c5136d0c11000d410103c8018902a9020401f353663c7601ce01a002010e15001b0c010108008104000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block26 (.nil))
      13 205 0x6b01ad10440804020203305d6001bc050e0000003b1d1b584201857d1c000952015701ef0187262a061301a8300c0005300101df01ff2e53020d06000000131a02ac2a0402253c26511801be011b0005680102900c3b5701853a602f01010a00000002845b0257234741601e0101010c00000021001673017801cc02bf01d80e0753040698480201d4026c600d10000000089106440401b50101fc019301c50e01d87817020e000000010533000a0801050a010800810300070e010601000c0e01010700810400150101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 282 0x1e102860202d92904aa028b1c0d0006018f01039801bf01d801964801c67f01830601a80c1200052601141d02f37e66627e069009400c000529018301f403ea01d716141e1a1103ca058b010c0000002d048701bd01cf0b01d404a15f31310a00000001042a000a71010901aa01ea019105d828180802022903dd3b029f6c02c50e00000003ba03a301d07405fa02ae7c6804010a000000069e647f01d402825402a505083700050101055d01060081000004040700054701050401040409030007530101080200104d015d0201904c231001a501b6132a18010a0502000001fb018332028e030e0c01082000071401040404040000000001080a00060c01040400000107008108000f01010059020000040458040200000c00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block30 (.nil))
      15 278 0x31101d04019e05016a100a00050f014a018f602d046a051e02010a0c000961015453602906020d6a14050a000601d701073507220180019302b05404010d0005018e01b534180c0602020233590d57305a050210000000237b6e483d01c521761d00055a01cf5a0191200e100201080a000701010a019a0100004e02dd5c067601dd01c757019201af23020c00000043018d694302a418060402a33c01bf690301d90e000000019501c67903da0173039b0d0800000001a9485201e41d162f01a8018f020a000000010552000b4a01f8018d016b69010201ff0283161302b60c00000002d002db2445019a02a201b901ee01cb0e0a0027000c1a01082a010e0c01010800810400150101000404470401000000000a00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 388 0x193a019e1102be01ad038d01960f00071301506a02f7019644029869028d0190490f00057f018c162e01b101df69010383019001905c0511000501be01f50e18360293450603bf01c94848490c0000000b1001e802a66351038701f8302000052e01122d01f501d27d06c70101080000000010000d01de01512e01a501c302a559473810010a0000003001b1470194018301d86603b002ca01d90a00000001ef0d01b85d01fc300c080402a00d2001ab01d878160102120000002c6024493604f5059c02028c370a50000d01c101097901e3692301b4019e018401d74801840b01100005270102da090f03c52305d0222642070a00000004b35e01854401b81e068f0f49018f019022000516016415018a01d401d527049501c801902e021100051c010105020006620136019e0180360388187823022308b8010c11000e3c01fe028e0601fe01fd482c46038602e8029e030c1300051b0158038a01d824120c064a03f63e019a018c4c5931071000000019000a0e01010800810400090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 176 0x2b101961001a801c256766b03a7090f00051301ae59019d02d91802e6321a03960d000514010101960389029b0601d756048b02b01910000618010990049f02980295018b029103e801db45010a13000d0183012c04786904a26801d801dd6b01d86c6803020e0014001644010601fc0c03e91d0101fc2003be018003b601910c000000045806cb04f30382020a03080000002600080e010608010510010801000e1001010600810400130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 348 0x63487d0290186f01840c01900c000501eb0101c245371302ce362a01993d030a000000136b60028d16321b0298019038101f000501e6017d01c540612e03ca01cc0d0800000002cd1a5c34200804020201c065022901e0080402010101140000000801dc56255f6f300c060301db01904101c71504103f000f01f901220503c804022301b44b40203001910f0005018501c801dc0201c10401c5207e14050a0000000702d46001e32a0404925e1322510606010e0000004a3e048054019a01ad14028a02ec140a00000002d9080e39018001f701aa01840b0248000a1901185304d52d01a402d70184018103010a10000d740101b90602e644022b01bf01971301f204100005550101ac018f01a8018f59029001d1080e00052e01b50c02e81806030303931509074002c4250e12000b2d0105c4018701920b3b04cc1b220800000003d402f709771102b701c90801b21e6c010c2200100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 212 0x164401971060457b018315290a0000003e4b018e116501f2019001080000006b01cc3c080201da0d2b1606780d0c0000004c771902bc14039c6c3c30013d000e590123019f025113018e16790a000611017802b702991001a2254847010c00055a014c75561b7a24120b01030302a04801b423021013000869018a5601bf018203018701da02e606040a10000d4a01523b431202c70a01cc6b01d7020a0000004f01d11a02ae796e6102c003010a1f00071e014701c63e01900187060398124402f60a10001512010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block35 (.cons rankNineBridge3FiveOnlycomponent_99Block34 (.nil)))
      14 96 0x7c3020203b501d30e01ba01f17536180d0c0000001901a9069b04024f03935201e602e602010c0028000a1801061201061401090a0106008103000613010107008100050005040104040903000b0101060b0104045504010500050101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 376 0x7801a60191600401e3020286090d00071201734702cc040f6a01ed69290b00071301050298274d01ac3301ed242447010e000514010f01b301f945031101f1018a4329480f00050293013201f31c018c029a500a04020c000f660101d001ea019d02735512155701d8531a0c0000004203b501cc019d20583b313507210005510196253a6603034801fc0101e8273301010e00000002ae2d70600b01a701ce606020000511013661038625018114018b3401010a0e000d2f014403c40f010227491703e41e0a00000001be02fe120c030302a1234c160a6c1e4f0e22000d4f017c02cb1808020202a02021074d01890102110005018501ab3901c348019d01f54b1b480c0005120103c801b1361b01c46f02da2224010a000000351b0786222c02bf061b000d3301038601f172060283029c016b6c1a52010c000000049802902a0402a60a1502dc01601601ab0c00000029000c2601028a5136120610355d02c70101a14f3f01b70e000000010600811a000b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 263 0x1d101c601c01004020202b63301d7482f01a8020e000000039b6e1b00051801b109029b01b4180d0800057d018c053601e30d01ff01aa0108000000018a019a7401f50401b903875c62030a000000069130019001da6c5c01d1029d0c0d0a32000f01c1014f6e7201cd02c00202a201d9039e340f0006450104873f5f01805e01ff7004a91017010d0c0000002803ee019402331e03a34c029f020a2300071f01072101ee03963701c94404f51301d81c4f01010c001200064b01060101092d010504010404090002ca1905f00701680449029b039d048f010c001700050e01070100081801000000000106008108000706010800810000010700810404090c00100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 251 0x5601b017041a01a76c0183600c000713014601ef0202019518194202882e02010c000000019201d433018b0201cd03b60330321702240005018301e7120504060301ee46028c482a3a111b1c2d10000015000c41018f4901d86f01e8483001a80e01cb0a00000048019604d1481c03e2028808101f000570010203ca7a02d52402c401ce019902980a10000d5c010301000a7401041502ec038d020202fc3401904801a7320c000000029e024c113401837e018a31019502d6490c000000002b000b3c0106ce7e433f3201b7038c260497010a0f00050101070a010701000818010105008100050005040104040900010800810800110101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block37 (.cons rankNineBridge3FiveOnlycomponent_99Block39 (.cons rankNineBridge3FiveOnlycomponent_99Block38 (.nil))))
      16 249 0x1801ff01880402021f0a3701c0600601ba010e00000001ef1501c801b5460190090f784701010c000000018732235c021b01bd01d90181570a00000004e77f5b1d444701ad4f0c47000526013d01ce01e10f1401d84503e302fb060f00057001bf01e801cf0203fd0501c017290d00055d01028501805301f8018e02d2595314310a10000701010e6401610201030006490104045b040100002d03ae01d40203b66801132801e420050c00000004c401c00d7301af018e01b8018c6c010a2c0013080101080200080a010206008104000d0101004b020101900f0f0201b80702080549023f056b0262030c410f020a05470205000000002400
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 243 0x1a25029f3909028402960823020a00000070293607324302cf3704b20e0a000000396401a701fc066605018a01bd029620070c00000003a24801e47c090449701a4100052201038601ba0d0a3e0303881739110d00057f01c53b4d70018358740294600b000855010a7f01d11502ad02c67b27364d1d030a000000200803f3210301c74f0402ee1c00052701049402560d77480901840201920d000a160107093e092e614801eb01c6010a0d000b4a015203f60d432c0701ce5f01d2140a00000001c1272801d65a0c03035a7f6b6c02c4264601102500091a0101a33767032134140196029d02c867020c1100100101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 323 0x5401fc01bd7902c805f0028f01b930250a0012000c02b6017d0201000001070081000075023602880f018804020279028776103604010e05022100066f0171024641154f018008040202019060302c342f0210056d02701f050286020201a5410634018f020c2800083d01040409000404090001080a000c01cf016f022401b30201e022200b351e0101010c056d0261123201ad01d62f780908056b020500000404270008018e0169040100004517111002f92c0505080000000b655a260c16018841081c00096d0111027457076801ea2c04010a0c000758017001e602973001a3436c0a1504010e00053b0101a101de01a03901cc060c650c190a0000000e182a5e018901d6420303010a1f000919016e02ce1b1d022401fe01fa3f0702010c1000091301040400000000010600810a001101010053020000040452040200000c00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block42 (.cons rankNineBridge3FiveOnlycomponent_99Block41 (.nil)))
      14 213 0x4450019c351c1c661e0e03010c000501a60162050c4e01306b2501860b0a00000011018f5e2401cc2d0301080000003301aa019d233e1b132202010a0000001c3b302501dc1b0302083700090101070185018d02a76532224f018b6f036b02f901a30c000000019b01ea5f221401fa0c030331029301a202c4019f030110000000092504fc49200202039e1201ba1f6b6c010e4100092e01521b2504fc019905010303a401cb02dd010c0000002502d62701c301dc4902df02f042070a25000b190101080200080a01020600810400110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 204 0x4b01bb332f28202003038d0b000510013b151d4f3602fb01d40301010a0000000d3c6812040201bf01a932170a0000001a01ec0194420303019d3b08222202900b020e33000d0189010688091a01d701d83602c44601922413360c0000006302f801da67046b1801e744020a00000001c435062f6f334903fb151e1233000b2c0102b014130101b0501c03fb2169030e00051301160193490101e72e1101d7014701010c10000c2101fc0f02eb0d01d903ac0f360193040a00000012000e12010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 259 0x473402bb312c0801b502f7180c00063a019a01c4038d120c04487301fe656c01b42411000501b40102c30203923a0302e87602e1240d000511011359019b2f5b0201bd2203f50c0005260101f101cc0183018e02804c01ae01d8045d0a00000002ee680f0d027502f602960121000f4b015d02a901a801a001de6901d101c5130f000d2d01028501d1021501ef350902a423020a0000001d05a43202e301cd02b102a00b19010a000024000b6b013a049353070c040201f55001d701a05252010e1300072f010a4601473e03cf01956d0202049c6c6c6b020c1000071a01060801050c01080081030008170101070081000000070005040104040903000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 358 0x18502390b072901a4020201f11802b701d8490c050183026102c64001e302bb7702a9220c0d0a057f02050000097804a514020201d201de010b018401d206490e0000004806ae0e02876001900d2c0f5000053b011d0d05c02101d25d01a4018c04b301d847020c00000004897e0a6b02dc019501895301bc050a0000001603f96e3e0201b003f202db03010a0000000606be2c0201932e03d1404a019610010c004d001001e1016405cb6b234a300c080204c2672a472b1d01d847021200000002e7028501c00c08020202931203f36b18094c4801102f0007160106d5084f5b039001ba184e7d01a40e000c51010c7f017d02010000473244018e3901a03c05f401f0550a0000001e018b05fd02a202bb7c5c45032103010c000000038f463001ca101a029e028519030a3a00070101080601010702000828017f0201000002b703b302df3f1a02d502ac080813000b08010108008104000f010100040477040100000800
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block45 (.cons rankNineBridge3FiveOnlycomponent_99Block46 (.nil)))
      14 273 0x2ce03bd02ae4b73170190019046030a00000002db01b401b41806047e6c01c3019548424e242401102900071501010300810400060601010802000a4c017b020100006301fc041a0402a91f39018b04f70a14000f30017502018a4972425d01b60101080571020300000404040409000404090001070081210012019c0104046f04010000033901cf312f2f0131100006410156510b3c192501a70190180d0a0000006614028701b80c1f05220d020a0000006c01d606030b7c6c1a165a06010c0000003420018502303001d0113b000e3801280402020c01842010050a4f030c00000058046947475301cf354a120a0000004d5e01b7752802b92207082b001401010057020000040456040200000c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block47 (.cons rankNineBridge3FiveOnlycomponent_99Block44 (.nil)))
      14 337 0x2011e041629034d100900057201231c1b0f1e0b251004020149484830100402010214000000019a40090c080201010e053501c016030e0000004d10780c060401490345370d4c39000501b6014847011a40270f480e3b0a000c01c40103fb5341048a540a1604080000003c040c392302aa6301890619000901d9011701d4085b0602080e576201d90a0c0f00091e015f1e3d2f361b01110602015e0e214b37356b01011415000f01ba01112f1c0201174c500a050a00065001226148260e6001bc05080000000f0c197d6a4901d801c80f1800053101592401891e0408018901173101904206010e00000001cc7424102d01f83349080000005b4c30075a5f5f223e022d000c500101b4124e0901830189142301b30101010c0000001901b1019e483d715f5b30190a0000005e4f0301917f2a220101012f000a150128210340201101c15a1b0a0a0c001a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block25 (.cons rankNineBridge3FiveOnlycomponent_99Block31 (.cons rankNineBridge3FiveOnlycomponent_99Block29 (.cons rankNineBridge3FiveOnlycomponent_99Block28 (.cons rankNineBridge3FiveOnlycomponent_99Block27 (.nil))))))
      18 214 0x1987f5f3113385a4b1c150a000000250f5008040201833f023e0f701c0006018d0101905b0b551810040202019040031d302c4c1402010214000000018f02e0495f0d03982063012600051201631301ff01a0382c02f00184540d00051f0102bb2c02fb4f0c02a91a01080000006575400201fe0193267910010a1c000c64019202d618018220028101b2180c0d00052a0143018602c00c06040c029c2a4801a20501010e13000714016b3b4d1e02db261701bd03010a0d00152e014f02000004044e040209000c1001010800810400170101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block49 (.cons rankNineBridge3FiveOnlycomponent_99Block48 (.cons rankNineBridge3FiveOnlycomponent_99Block43 (.cons rankNineBridge3FiveOnlycomponent_99Block40 (.cons rankNineBridge3FiveOnlycomponent_99Block36 (.cons rankNineBridge3FiveOnlycomponent_99Block33 (.cons rankNineBridge3FiveOnlycomponent_99Block32 (.nil))))))))
      22 176 0x4d4101f21d0190573b171730300d0005220101916601b70e401f401d01030a0000003f01811c2f54040401f0601c441d00053c013501847b2401b52d326030010a00000038150f0386140c0602040801b801900190303001100000003e0601d30d7501a10c3c039d01be2d370009190102932401de0c0601801701bf018c0460010c1200113d0101060081040010280153025507018c1308040103604020120e3e010210054f02031800190101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 241 0x1ca01a401f9080439242705d3030e000601b6014903ed01a3286f0902b92603d12201020c00000004de02db01e6062a0e019902ab18020a00000008956502f2029002b604f601aa130800000001e101a0039e1502846101c802ae310149000e420155019503b97101b5334801903c0d0e00055f019504b917038e01c401a60201080d000561016a01d5394a02c402028103ff0190310a10000901010e520102a8136240486f04990190301602010c00000001e4039a2d36029f0c2808ba24250a000000010702ce02ff435c07e003083100071b010404000004000c080110140101060081010800810800110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 275 0x11116a385a019031019060310a00000005041e0c0298018e01c05c1b000601cc014c0104028f028c34300f01010a0d000b01c00103d7019706019703b90e2009080000002146230183635f03af3101901c000717010501a301e32701e9043503a94a0315010a0d00070180013801a702dd4a2601f93c02ad0190460f00065101476a01c201b2019104d824019d080000002201ac7203c20c03ca011d01ee6c242000052c017902b11b5405b02e3001080b000b6a010b3a10019203c248018101f901cc01be02010c000000019004c901f4025a2304d02004010a25000e0a01071901051d019101bd113102ec01eb01bf1a08000000040412000a08010106008104000a01010609014f02010300050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 253 0x2702e74126570e01e90408000000217301a110040201f2171901018b050c00000002d61175110193471f02082c00051b0106690113049f02a20402044103fd385977190c1000075d012e02ba03922601ff3d044201e4019048010c0000001f01d904e8019d1101e801a801e72f0d0a00000004c24d18018117686803810800000001c86905c51401dd018301e302a001890730190c4c000501010c4d010000640102e5018f7402bc4001e00e000713014f020b01ea4c019004c001900190490a0000006502c8029c030a04d179410301d0018c0d0c000000010500812c000a26010000010804000a0c0101060081040011010100040451040100000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 266 0x29202dd2801cd01b4073002f60a010a100007470105ca4a1302cc406d0901b6019044040f00055f010c6804c8230201b202c602a048010e000501a0018503a604f43b039901d5019001d842070a11000501010d01be0106e902b20471038003db6a6e1b31210c00000001d804f602842e611c03dc019802c74206010c26000901a80106018c010574010500810404090600157c015d02072501da4601aa01c501860207020a05590203000001805779154201d66a1808110a00000001a72312018001c9190190110834000506010625014005d601d9231806045203931302a202c424010e0015000510010800810300081e010000000001070081080013010100040457040100000800
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block52 (.cons rankNineBridge3FiveOnlycomponent_99Block53 (.nil)))
      14 184 0x60102f15701df01a948018e02010a0f000801b5018e6202a7018f54120402c702db546c0f00054a01150187018c0392300303b314586c01834f06010e14000716010704b502c4247202ef033801d5040e000e47016f01d45912691304af4901bb0b120e0005140118130c04f201bb626803b401a23204010c11000716017e7b02a206028e02d603b00963010a0f0015330103e3421c03f003bd04fb6c6c3b250c010c1100050d0104040000010800810800170101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block51 (.nil))
      16 223 0x3e36e018e496101a87e230e310a0000007d720191021f0c7c0477018008091f00057f01dc01cf150a0e01e6011108000000746f4a5f7724144c0b020a0000006301cd6b0402944d50020800000001dd5a434c0b3b610190240d3600057301d5023410080402027861380f01a01e02011012000f01010b6f01da05c401ae018d019e01b401d6016c6c01cc0d0c00000001977001ed01cb02df1004045a03e601d8483c54018f021000000001b7039f302b01ca038701aa029101010a000000010500814a00081e010708010600810300120e01010800810400190101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 292 0x8667b651803f8463b4f090a0000000777018405bf2f2e52040c1a0005260110039101d365303c591301ff038902b2130c0000001902c72b37078f02cd0f09032100054d01053d1001fe01a2315302d605f16f6c0f000526010a01dd010901c701c7029c03eb03ca04302b236c23010e000501920101e53b4e03bb01c001840403dc240e000658019a37028443019d1404029f01f1019048190c0000004a02824303e43403be2c01e736130a00000078100404216312300f01db5a06604818011039000d55017106e203bc516c01d8063c2a0c00053a01010300810000010808000942018c01ff02a77d01c6028f03d30296401002010c130005130102ad5c02af1414210109c701010a0e000b0101070a01060100080a010108008104000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 219 0x3605d53e01a601ce01fa0f0a080000000601c301a1018e01f108ba0201080000002b038101df01f84903cb02a82601b301310005018401b3018d054c019e0f7c03ef47020a0000000901f702a103983e05df018b170d010a21000d019c015b02a002a50d7402c704b202080d0005450108db4001da553d0103b301904804380b01010e000000010400811a00064501073b010701000843017167029501861101dd02bf244801d90a000000040401e001f0527901d2351302ad05c901910a26000701010808010510010801000e1001010600810400150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 236 0x19e6402af043a01ae028b351204020f0005790101c802e33b0d2702a003664201970a0000001702b22b060902987d122901b01f00051201a14b028752018802e61117080c00063101bb01ab01af3c060303427401a60c01d848010e13000e018b01d427087b03ed53154b300a00055c0101f6010191230d6a1703823060300e000512011d1a79038d612904c77c141719010c000000095b095c019460100701040202038060019f0210002700070a01080100083b0102bc2303f501aa039d78602424010a00000004d0029f510901ad04be19018b3c020a00000025000c10010106008104000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 287 0x96d01920402022176411d01b307010f000501b5010299067379300933061c030b000501be01ba371702a241480468180d0a0000003b0701fa018e1209065001f76c462e5211010122000501e401b14c511d01c47402800d0800000038332a01e0580601f802c802010a1c0009190114782a605a030301cb01981d3c01850c10000f0186013f550201b501904001802f01010a00000003b402e4460201db0e0b110b1001840d0c0000000d5602bc2a53061002830f01916c6903010e37000b40011103926202028f22730c48490a00000001bf07650196360c0302923d1c484847020e2200071301019e15730297790183010208000d000e2b015a0193019001cc481808020903a96c5e01da0a010210000000010800811d000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block60 (.cons rankNineBridge3FiveOnlycomponent_99Block59 (.nil)))
      14 205 0x312002bc01e301ad6802ef02080000005517340286092758080203ae761b1e00051501a7370c02e40201b02a1901c101ca0c010c00000001c701d81a01b503850d01c23b0800000012018070019957040201f35f3001be030c0000001a03da4501a84f02c34b070800000001bb3c020f2f01af019201833f020a57000d0101052301cd03861b5015401004024f02bf2401904801904007021200000001081c000f080106008100000000010700810404090e0007010106090159020200070b0104045504010500050101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 234 0x43084c018948240c010f02020202019048019030140201010116000000212456495e040201f23030200f012b00054c016a01931f029d03029301a001c6060d0f0005018201c303b701d55e1f0c153501010a0d00080e010701000c7e0101be01a53c08020201931f01b668292324010e00000001e301be0c01db1e02b9020705010a000000325c02d04801e9022902a00b020a0000002037063802c02f33090843000b4d015301b46c0165030102a502885e0a00000001fc4b028d0b03e901bb01b602080000000108008126000a1c01028d02a96c6c01910602986e01945f50010c12000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 128 0x1c101ef01e338241808020903a901904801901b111a01021200000002ae03f506045334019b02a04801901a220c010e000000028501f551080d02db01c601ca08010a00000001c202be018f01b501a702ae02c3480190490a59000501010c1401050c01030100091c01081001050401040409000107008108000d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 363 0x1401f80f02844402040384019e4c180f0005018e012701df09018c021b0c038b01900d000522016d680191029d0d01852801f90c0005018f01ca02bd34019201f37b424602010d000501ab01d3019e2206233d5f01bb5e32260901010e00000003b30401bf01b670019c01c00d0b010a24000f0289010b4f01da3102ea01a02017010c000501ae01163f039d02ee0601e801b6524b01d748010c00000004f001b43c1b6101a501aa01bd1201c70a0000000583313d02a71f038c28090800000001ab058c21031101c402d16201cc0d0a48000b01a101079d040209029d01f601c90e01c7130a1000087401084001030081030007420105040104040900012301c706eb34376201e705b201ab6a030c0000000e08e001d05504b21e0187018202010a00002b0006280106008100000107070006220106842b02986e021902b202ef029202a0101003020e00160005080108008100000000010700810404090e001201010061020100000600
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block64 (.cons rankNineBridge3FiveOnlycomponent_99Block63 (.nil)))
      13 256 0x7a02a42956065201a0764a01910d00054c01d002dd02aa741b0188440a020c000501a4012b0c029e02bc63018101c3446f0124010c0000001002e20385360c03030e01ea03b16f490c00000002b502800701ce064e7702d30c023600055701934d36019d01b52a102807020a00000f000f0184016f01d05308023701eb60500c34310c000000049b652b2a04021f25018a52173d038c010e000000018f481067615402ad1a5901953400052c01e201c060270901cf01a202af300d000b2d010391048b01c5106f019f02a07d3c080a00000001c902c601ae01c15901d86001b838010a0025000e12010108008104000d0101005d02000004045c040200000c00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 255 0x1bc652501970b5430010800000005fb01fc4b6201980285029e1413130a00000002990191460148120c0301db2646525b2b660302021200000001c40282586727019d2b019c040148000601b401055c01be221401d01e1c01a601d86b020a000000019044019201b301c501982a07081f000d4c011102b301c5240c041901c111320501fc5a1101011000000004f00312038a01920f2836080000000106290006620103d22c102d03405d291201f401bc010c0000000014000c3b01a101dc02876c02dc1601860b00050f0104963f1f3f4501ce02a025080000002b02f901b002960c6702b36a02a0270a1f00050101100a010108008104000f0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 231 0x3ad018f029f2501a778028401d603b4018401926d0c00000006d60188019602c401d602c80181019705040a2c000936017f020103000601a201770201ca17676201ce1b02f91c5a3647020c05021400123d010a3b0142347d2e3a03b306056d020420133c01df160a0c023901b901be02010e056b020521000c6401010700810400085f017102026b02830306373e028d30010a056d02018f029e0b6e50366a2808010a056b020500003e276c4f0501ee01cc0b163000091501202b7601c101a401a5180701010a0e00051e0100000404040409000404090b0010010100040469040100000800
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block61 (.cons rankNineBridge3FiveOnlycomponent_99Block58 (.cons rankNineBridge3FiveOnlycomponent_99Block57 (.cons rankNineBridge3FiveOnlycomponent_99Block65 (.cons rankNineBridge3FiveOnlycomponent_99Block62 (.nil))))))
      17 277 0x3801874b0603a7027202c06c6c6c600c010e0000005503018501ce01ab244c03df6901d90a000000080201c802e20283049c01fb3a09070a00000001043d000826014802a4028e040202943202ae01b6019010030c00000016000e0a011801cc014b02261d0f0e220198080108054902384c1b0822280e6701010a0547020500000000730191105020080404021f6f065a605c02010212000000018e01cc06356d2311654a30304600052d014c01a30c018548735f02080000006b01d402ae30045534040800000026046d01f630022e272d0b01010c0000004a01e9190190180c060601c038583004104c302d020101144500132a01530276222002177037203c050a054f02030000010800811700170101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block68 (.cons rankNineBridge3FiveOnlycomponent_99Block66 (.cons rankNineBridge3FiveOnlycomponent_99Block67 (.nil))))
      14 238 0x1cb16050d0b140204018e0b00075f01052c2b01c401ce220b090800000030335927081d3701a903011900062a01065201191801bb72052f727f484602010c00000012018601a20205300202f00f020a1f00051801053101c005022104021a0501d3305f020c0e0005390100000202028c01ce213304049e23020a10000d11010107008104001673010404530401000002c179077f0819342e3c311c150c0000001a590e0b74010201902d640a00000052213b01c4310926310800000002c104018a26551b01c438080000006f21411a1201940e7609040a00000002a20103021e01e24102085d001a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 288 0x213e01d51142018501b719080c00065601bc5d620428045102f14e310a00000002c9018c0a2c1c1b02e6625d3c1c000620010324642b0a3d01a802dc08000000462f2f6302c501b31b7529131a000601ba011701b101ad03ab02d071029406060e0005130101a0019201b8581079028d6a02f0010f000678010e01ba015902a22408043d180102da303028080f0005240101b43d7b1a194850058d08000000481103ca3972360c03d12d01cf0901840c1f0005190102c155019801fb064901cf01bc2a3001a8018a06010e160007170106bb551701852102f639019f0198410a10000d470102eb6130620c063502b74c080c010c0f00051a010602960d03911003eb02e45e02020a0f0009170104040200080c010108008104000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 282 0xb0403018a3c263130302e020c000511013c1677601e01ea3a2038040b00062c0148704b322a6302d1010800000006142f0101bd6f01a70d0800000001c8501e295b22322c403c26000601d20101e20a2b0660250b03b108000000000f000c5e018c029f019024180107044f01eb766030019048242002010214000000019802a101c801ae060f0505bc481b2d2c000556017303e55b01b42502c81f01902f020e00052d018d0101d21b033703be7b01c3160a0e000c6201bf01bd2102f86a02921502901f010a00000001bd048301d0028301d202ce018c6c1f0401010c26000d480104040108008106000b1e01ce01e603a205b402871a01d7013c0804010c12000b18010107008100050005040104040903000c0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block71 (.nil))
      13 321 0x18c01dc557a305903a348400304020c000000483c1002b65d04f657034801912000056d01b70185330a0602a75f02d0192f30190f00052d01f301ae3101df01c14a04b707060190240a021200056d017801b401be792401a24f04d101903315100005420101c5048812452c04c40a03080c000701010701e001e502a80502bd0225018c1f03a6130a00000004c5081b0184036501bf01d84801900190010c00000003fc01fa120c0619048365442f018e4703010e3b000f7b0133018101a203d1044a02e401964848781711000614012704710c0a0103870d2401b46c6b01010e00000001071600061d013c01f0019b18029e1b5a02ea02f3110a1000060a010800810000050009160105040104040903000908010106008104000c01010617015d0202e40d2801d00660072107020a0502110005010100040459040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 236 0x1b2573803fc6c161a0108000000370703f70298240c4f0392412622246c6c6b02100000000401eb02f2029a2577018401d83c0d0a00000012019f028a313c03eb1002b46c010a470014019601b803c601c003b42b1d7819080000000a3401bd04e3018d019504c701a202cf490a0000000106008128000c56012a241404bd44040190018f12028f01904848010e00000002d0063b03fd481e111948010a00000003d5018201ce0195018e0602fb01962304c603040c000000462302852e02dc6c5e03084a00070101070a01080100080a0101030081040008110104040404090004040909000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 411 0x101c0029c01cc018704d401c42f17030a000000414e029f254e01ad18080401b8018c01b2266c6c6c6b02120000000294066903b06c01c801bb1601ef02c50a0000002901d3244707a62d01d71c480150000501db01b9068036028b730101d339019f600c0f000501ee0101932b01ec5864049801e801b804050a00000002b03302917b048401d501890308000023000f0294010a0282016d02641515028247601802a1018f48484305010e056b027603e01702e7034b4336124008010c0504000001d21f2001b501df03d9450201010a000000040409006c020282250a04c6018f020800000008140b01fa2401d802b20c0603d94301d801d7020e0000004301d002db02e704d3183049080000007a02e21d2d049b019202e801f406020a0000000106018c001256014e0601c33d06d201e1019037050b01010c0000000d2b04d10c060601f101ca1a6b365a48490e000000019d01af028a019608040403800a5333167a5c0302103f000e0a010800810300060d010102008104040907000e010100670227161d01e307019001eb2904090a0565020300001700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 297 0xe106d280402652d30300f220c000501e2018a1138115a59540d0800000015018838040202533f0e144c18000501c40111234965180c08020250407818010e0000002401ef6a0212090659394901cf0a0c21000f01b001292d7902f12f094f38100a000520015a281001d102cf05061216030a0000003602973c1f039410040a1a000601ab01546602f60301d4400c02df09010a0e000d64013e645c781e02ca1405080000004f4002a40288028f3b1e140800000002c62a5b3d0f031c4002d401bf07130c2c000b2b0102ce6d2241010401bc01ec0a7e12010c00000001aa585e2b018c01b44801910820000b0101053201b003963d09570802026b1202b36c01b301920e0000004601cb01a161040294028a02c202010a2600130801010800810400110101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block70 (.cons rankNineBridge3FiveOnlycomponent_99Block72 (.nil)))
      17 94 0x106008104000e76011502966c4e028301ea01b46808ba0201b4250c00000001a10582446534018304804801907a16010c28000b1c010616010a1a01090c0106008103000819010107008104000501010504010404090300160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 258 0x501bb01ef3901f7320602eb044425018f240e0005140101b879018f0c060302ab28019b4f06010c11000b5c010801e601018b02d401fc171a28382f01900d000601b601eb01a21818604b4c028811602f020c0000000901980b160903920184049001c0240c220005450161018e02ef06024b01b25f2202830e000e4a0102bb01cd02984002ec01a0029c020800000001c801db019201870b03dc3501d801d82349010c002700074f01fe01b77d5d01d7018f01d80f21190a0f000d52013b02a74860180c080214028e6001922c010101100000002c7e22029704841a01f00501010a25000d0a01010800810400060f0104040404090004040909000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block77 (.nil))
      10 344 0x1f4604c04c018a311778010b00052401053b02bb28018703d805110f050a00000002dc5901ab6c48019101990186481f00051101301d03960102db092701e808010a000000019251039802ce0b615f6c03041e000f7201f92f686d73471134041a048e190c0000006102a76012028e0101a501c001020a00000003e3028e22026303df019c3a1b2904320005150103fe03f602c3060198213001f65a1101010c00000001070081000000007201f203a3064801c92302d009029c0a2d000d019f010404040409000404090900090189016b022f68125a021c01897d601818010c056702130402cb51363701b060141d0a050400007b01d810080402041501a9405d130c02010210000000018a01900201ad030201ec1108000000019001e304023e32354b01b4050204015a000514010b01dc53250402018202252d0c5c44010e000000413a01860190411601c90191082100100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 257 0x232301b7050b01bb0530300b000501b60159262c022f01d61c0208000000187510275302019e0184302409041b00056501db17056e3601bc02030800000002d828063753023a545417000b01b90159050d0c0475120b351348018f01010e10000d01a00101c601a601ff21029348260812090e00054501e6018e44530c03b26c0116490b020c000000029702bc028309028a02cf01cf16581b120a0c0000000129000b69017102e04602301b1f038e48010a000000010800811400094101e6713e6d650402039e1a64028e0c29020e0000003f02ca08b023232668050800000003e51f070a1f5503dc3a3c0d0a00000032000e12010205008104000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block76 (.cons rankNineBridge3FiveOnlycomponent_99Block75 (.cons rankNineBridge3FiveOnlycomponent_99Block74 (.cons rankNineBridge3FiveOnlycomponent_99Block73 (.nil)))))
      17 215 0x550d2f01da3602a2204108000000460602a008040401c03c04403c0201020e00000007c2265001d802a16a2502018e1e2a010c000000019c28019d7d01e801c8565e0c4300052f0103bb6d3701e501018701019048340e030311000b5101028f03048203cc018c2f0190751b010f00051d010b480103c001865528038123250420250a0e00071b013e01cd213d060601d9018001b7019030240c010e1400091401059d64277b7a06a2051d080b000a01010504010404090000000600061601630200000404620402000000004f02011000050101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 180 0x6030901813f050201da01900640030c00000002932b440101021d41161c4801d90c00000001e1019701e9090501037464462625029e020e000000028a700c484e31028c01f70b020a490007170128029c0303260302a3300902c75f020c10000f530102410105018e016c03fc0701860a0000000201c901977701a95c1a5b06010a00000001c402bf7701e2647d0e05082e000a1c019202ae1401c9753e03b00108000d000e12010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 333 0x1c602d502e802d3471a01cd058f6601dc02010c140006019c01f02a03935220020201f45704950384200c010e13000c01eb01850202a002b7580196027b18029701e0019047020c050183020289345a01d402022101ea019d687801d90c0504000001bb781701872901d84818080233029301d86c01d82226180a0101011600000005ee6f1b02af049538290b01015c00052e01e702fb020202a51c6d4a01c60e4c4602010e1200096c0102cc01836e4961019a714103d4030a0f00095c01010702000a7d017f020100005d03df440201a0285b018b01ab01f1181500054d0121019d01f304a0029801bf17030800000005e20f0b0294060301a401b601e301cf02af490c2500060101061f01070100061f0103a403f50204bc6b170a01a901c71731010c0013000c08010108008104000f0101007702018f01ba252c02024c1d02ba0e0a0571020300001700
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 274 0x6c071f7702491701c108000000063701962506180a09080000000a02019f4a2c0202627b732c050c0000002c367101ad5c01b656061236000601d601c9510198019455240c010a000a15012501fb5e1901ce4e019302080c000901010501bc018d0211692c01f83a660900060198010287039b522501d847019c112b0d00050186012604b3083a0181036d04a202b40603010c11000c3401922c2701d50665551001de015a130c00000002f901e21e030301914f01d9632401e83305010e2600050101094201d002a8272001be01fa6401d901cf3e35020c12000720010a37014b02ae02ff3904018304f56a02010a00000001080081160008170101060081000000070005040104040903000e0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block83 (.cons rankNineBridge3FiveOnlycomponent_99Block82 (.nil)))
      15 142 0x1dc04af240e5e02ce7d01e0490d0005340102a27101af029e03946001f1039308028e12010c1400056e0100010009540106d91c5830059226227801a8010a0e000f42017d02010000010707000a2a017502018d361101cb03991a020108057102030000040404040900040409000108008122001101010004046f04010000000057020000040456040200001500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block80 (.cons rankNineBridge3FiveOnlycomponent_99Block79 (.cons rankNineBridge3FiveOnlycomponent_99Block78 (.nil))))
      18 282 0x106008173024602c24e01df462502bc0301010a05710201a234039301ad028e2701a8030805040000522a150703940804024501dd6001902804020101011200000001bd028362300c0802020901cf207001b5071c3c0a01010114000000482a03f604020b02dd0e28122e01a801020e000000365604a61e1e730196038501960d0a0000004903d502bc0202029b762d01c201ef11410c0197000b0101084e010404090004040907000970016d02094b4f01db08040201925f014e4220110e056b023301a14b02040193018b60052a01010c056702029b5e62144901840b02080506360006310104046504010000000051024f3b211f2149172108054f0222102d1f1e02019b150f020a05040000010800812b00110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 258 0x602b7705020801ad3d20110a0000000b083002553d018d020800000002e301064349657646080000004102b84401ab19070190212735000501b10102b4211f03bd0f018002b40d080d000d1c0103e220257c1b434901db331101010c0f000f01ad0169270828100402090189481c7434130101100000005501b8657348120c0401da6c37494c72040101011200000001ae01cb4202b7613a029501cc01cf163d000a49011e76296b535a01974812090603029d2703f825100000000018000a2801cd02a45a44057202bd2a0c010a0000003e406202b8018e12029f6006070a1e0009170102070200080a01010800810400110101004d02000004044c040200000c00
      (by decide) ⟨32, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 178 0x70750402021b4b5169010a000000420a450e207d0f021600063601055201c63401a1019e512506000000000d000b630100000200080187016244746202bb082915080a000748010196451501f5120c040202e81c01982301010e13000b4c01026b30029d290802a03e524848010c0000003101bd610c3f45049c06110e0a1f0009280100005002e05f746c361b120603b36c67630a0451180201011419000d16010404040409000404090900100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],133,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 263 0x54f019f0401000004b30291451e2d454f7004b902c413000601950104040900040406000b01d901970202c401d6043e55029d5a05012c04010c05019515000801d501018f0200000404018e04020000117e01af0553018e02f53d01840d0a00000014018c018b024b311401f302cd2c0005340101a801d03d2208040201d032491720700f010110000000018d30295201f8241819080000000a74604f5802c2416203010a31000a0101061601ae02ba22023d1202cf0191029f12010c000000029d01b55e1701d04b038001082000060101051001051a0107008104040900010800810b000d010100018b021a2801c54d0b01b801d00108050189020300000404000000001d00
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block87 (.cons rankNineBridge3FiveOnlycomponent_99Block88 (.nil)))
      15 361 0x3b01fc01b74a02a802d901da10028d01a002e81300075501096e01a504010300061101019b0200064d019a0100064d01053001a10248018502ee7a7801bd028002dd46030a05019d0203000004d810018a48040225454502c702a2490c2a00060a0108008100000500051f01990100061f019804020300066d0100000200050f018f040100000000018509000508010184040204001001a5016f0201bf3601cc028c5229180108056d0244095d7648041e0e10040202315f4838583010040201010118056b02050000260402b10c0201b1362f0c610a3d000753015c22623b4801fe045a02ac010a00000001d37717018a040203db18023318010c00000002e902dc066701c7762f016c01910a00000002f30a01af038e2902a00c010842000d1a01040400000404040409000404090d0007010106250169022a6401a73c0c0810010805670239346f440e01fb050210010a056502051f000501010063020000040462040200000c00
      (by decide) ⟨32, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block89 (.cons rankNineBridge3FiveOnlycomponent_99Block86 (.nil)))
      12 149 0x2f21422b010141062b01af0a0000004516122201946924010800000001d22e0c0a64382a02820c010a29000b5501646c112a296b02c007080000005919123809402501030201018902a7010e000000523a16018e50655a02082b00091f0121018f551736240906026d041f49620a36330201011416000d1c0101c10d2173714434028e340101010c0f001601010041020100000600
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 254 0x35b0221640b0512190900050e010509750701217d1a080900051c015d042f010401902a0308000000018007190d4d6a482424010a19000d018e016c1608291f055b02d06c412b0c000537012301b0019201aa245101010800000064018b616d5d018d351501010a1c0009180101ad4a1001eb596c082c320204010e000a3c0171530183695f01e801a254331c0a000000210601901a3802d60f2750131d00053601dd21600e4b01be010101b8028002a8210c11001353010202bc1f0101e83f583601b3070a00000001b56101ab019f036002a46217018c0a2100071f017301c57a6c2301090601a502019907653d6c240f020101141800140101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 259 0x293f5f03ff120b080508000000762167043a54334601f1034519000512010b533901ae2802d0134812280e0d0005018601100185295001a202ba24430f010a000010001901c2016d023a4a0501c401b107080108056b02060c0501a414032c0204028618010c050400001f1a3201961201de1e060c010a00003200050185012c1008040218062722132820300f0101100000005401bf04022801f81b290438102100054f0102821901a3476d350a1b080b00072c01020800810000000001ed02101c1c4d2101f303030a0000003301d5186512512701c130010a2500071501146959711904027e01be2c48010c0e0009120104040404090004040909000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 219 0x4040900191a02af05f4116203f302a03801d612010c0000002e04d802933101d902990282012600053c011238019f0401000001bc018301c05e5903b3060108120007019801029160019001a76c019f5e31080d000601010b7801019704010000029849482a21284103b91b010a00000070039f0a023501ce053e01f6050a00000002950c030f43450901cb48420195020c37000a1f01f006040220634a018301ee030a0d0011400102fb22480601f92803eb1b21130a0e000801010504010404090003d278018f1602152d040206b723070c1400140101000100
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 312 0x4040200076201b50100056201040080018f019d471f019902d81704f102c2031300066d010801ea0109019601a9020200052b01a8040200000f01c303d120018e4a300c0802018403be01d802d01702101d000e7601af0100057601d9504a5701b401b35202dc0c0c000511013803d50302b10a02ed614f10010d00057d01080100063b010392028f0d029302e902e101961801c03c05080c00000003c2038501a42e4d04ff019601a5270606010c00002c000b0184010f018c01a50401000004be74235302bf1e5d0801d8600c010c1500052901090002a102dd540180317301c504fc12070a000000010300811900063c010b4801a304010000029c6e654c1501920e01fd01903c0a030c0000002c029a01f901a7560a029809082600070e01010700810404090700100101000404019b040100000900
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block94 (.cons rankNineBridge3FiveOnlycomponent_99Block93 (.nil)))
      14 215 0x1af0200065c01ae010005019001962a019905c001a20a01ed01bd02050a0000003c1d02f83a01b6184b03f50190201022000919012b6802f201b008977d019701b3253a0e0111000977010a6f01a50100063401a4040200052c010900611302f0019736240c04049e01d0021e01ba070e1600094501073b01a30100065d01a20402000001a401de2801a1060401cf01d101e4070a0000007c01c44b03be03035a03bc2a01d83c0d0c0000002d0007220107008104040906000d0101051101990401030005010100018f0200000404018e040200000e00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block91 (.nil))
      13 237 0x3113018e5e018507040108000000504c670f01c001942504241900050f016622121401160a0203b0010a0000003301e2072a0402023a567c442808010e000000040297032d0f06032b3038483e0199020e33000c4901e31a401a2c0202c52347020a000000019f4e02a20401ce544f01d2081c00091d010282015949432412090601db4801d206360f041300054a010c4601ea1a0101ce28132f0201d703ad02030c0000002e0401e560780102b77801a92576010c00000003a36c6e261603030302c46c2a029a60070501100000003d00140c010108008104000f010100510200000404500402000000000e00
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block90 (.cons rankNineBridge3FiveOnlycomponent_99Block85 (.cons rankNineBridge3FiveOnlycomponent_99Block84 (.cons rankNineBridge3FiveOnlycomponent_99Block81 (.cons rankNineBridge3FiveOnlycomponent_99Block96 (.cons rankNineBridge3FiveOnlycomponent_99Block95 (.cons rankNineBridge3FiveOnlycomponent_99Block92 (.nil))))))))
      17 321 0x47140402c72f029d6101c5130c000501ce01028a01de0e7d7201b602e702c36c6d0a10000a01ef0108008100000107008109000a01d801750201dc3749310e01e84801080571020300000404040409000404091c000736016f02182501d1040202018c04146c0f020c056d021074174c6801a7210108056b020c02056a10020d040180110a05062f00087c010404670401000000004302281109201234230810010a05020000018a161a5c7222355c080000005d274c1f0404276402c1253200052001c601bf20571f019024170d0b00050f01381029023f2402d642180a00052101019c01a90402020190621a3f360a0000002c5801803c020601f41375010a1e000d4301018a01967a0c04022a6601cf4b05020c000000230b1f1d48370c0303b3010a1f00071701121b063a3918272934143e019a48010e1000200101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 157 0x1b1e01e802e707070931781304020c0000000803cb6201be180802c7046a6b3001a80201d501011000000001072d00062201182549018f3f019e01c30f02a148480f00055f0101080200052f01080100062f010704f702da320903a71d0304010a0e001040010300810106008107000d360105040104040900059202a202c730049302ab6c6c01cc0b01010c17000f1301010600810400130101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 314 0x29302d0583b52039b653340090d000501bd01b80b6b019d01ba100401dd01a7018f0101905c0301011000000006872901827d01d1593748019027000501f30102fd01e2421904ad48043e0653310606010e12000b470121069a08040193018d01d107480190434e0c0000000191070201e906ff6501e04801905a122500057601029c1f049f029201d6066865074a01c43711000e610103f701e8018e3a018e0b06d501901408501d060214000560019b02fa5c7408483101b75d06bc0d00056301be7b01c102b95c793302e714050a0e00091b012504d506d901f7019110018022140c06010c1200090101074201d904fb0402b57c3916404848222648010e00000001ca03eb4802940190028901912201d8490a2600070e010608010e0a01010800810400060f0104040404090004040909000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block99 (.nil))
      12 363 0x160195080901a901ec0401bc03020e000501a5019f018c061d1a01c7201b053807020c0000000d01d709260a055b181b00060183010301917d455d05083f010a0005740157290200057801960d37160630161a301816010101140000007a6f40501103862a19081c000f01a7016d230199570559020f39190b00057a01d00c080730770c6a60250b3048190e000000220d01cf03a7018301cc0a03080000000b5701d14e0181183078182d000501970101821864019660180c0601940192382107303030240603020101161b000b3b01333d090202e601d603910820110a000000161b01f4412e04c248487e130a00000002b102b401895e6b01fc170a01032f000923010d1b010c04bc058755502a0a01d86c6d0a0e000d4b010305d2487505048201cc240c010a0e0005300101070081000000002d51048e24120d04b301916b250a00000052039801eb6c03c754010301d501d701010c2b000c01010504010404090300080101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block100 (.nil))
      16 421 0x5b776102887d1202b7019e6b019048490c00000027018e01b42f1f5903bc039b7902cc6c240005140102854b01c41102a501d364741e6e04010c000000656c038402e85603c101ad4a01b8070a0000005e02e36f0c243701bc039501d17435000e01a8010a02a1016d0201b0018f0f02183701d00402ec0190018f020c056b0226029801a44901a51801a74008018c04010c050400000283341b029201c02002e047013b000554010601d7012101f86f100701b0080402fe01960190610c00000001e84402ab01895804ff3c5426230a0000000301a102f601b80c067f7802cf48486719110e0000004803d62d08029940532b01f9010a4b000d0189010303d7064e0a02a801900191080d00076f0102f12f028e390c08045503eb484602014748011000000001a701a87502df01b402b918048f6101a717020c0000006002af03ba01e7390f02932c01c7029201d84845040e000000010449000a0801050a010800810300060d01010600810404090700090101062c0167025002bb0401b13b130a4760010a056502377502b2064701a42f02080504000000006102012600050101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 192 0xa01c5010107008104000a0182016f020194041e1e1d018a2d6230310a056d02083a02830401f02502395c050a056b020500000195254903a51d11012e000532011201c8741201ca2d411f48190a000000244601930201c401d93002b104030a00000001b201c6754002f601a11f01082f0007160101d1540d028702b4490401cb09010a0f000d3e01665201b208044d4d2a40403c0202010e00000002f061302b17490e46080301010c210007100104040404090004040909000c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 252 0x1e1501004467f5b01474848010c00000073510a0301af0284100c4e130a0000000602c7300c08020277124f24323a4930000a019a0101eb0190032602ac019e301506030a00000056018201f72001e14b01b83e241f00051101136001b84e1c7401cf02ea070c000510011502a014020202a82860300b000d01970161511562606b6774016b01a2370c00000002c049177540630184290285370a0000000285018101ba6001290c1a102e000531010198381d200c025a01c86070400e02010e11000f2b0102e00b01d03c1d02981614120c00052b012f01d33e0403b3017d13080b000f1d0104d324069927201101813d09010a0e00120101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 203 0x7501d21101870192333602c40c0006019a01770b02b601b503be5d2352040c000501890102b30483582204fd10019d63181e090f000620010500810300096f01f202c60201db76150405018b4701010c10000b5b010817038204c401ba04810802080d000d6201180393183e2e4818080228038a6c45270501af180a01021400000004040000000004b3522f018d3702a502e43501010a30000801010b18010106008100050005040104040900010800810800110101005b0222185a038e02040101080559020300001300
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 326 0x2d04f049904b40f05981e04020d000501e40101a001f5018e04018501fb069801d8484404010c1400071d0103d56c04b202d12a6602c003c10101ca01d86b01010e160005010107410187020c05f7029d01ac6f018818294f190a0501831400053e018b03f70f02a90c6903b30635019d01d81000063d0108008103000877010701b001810247294f1801db7502c70c2d010a057f02030000019804a7420201e1028743194b4501902500066601a21403b305ff330a2d01d00800000001a86b018f765b5401e301f402030a1e000b5b014b1901ea6748069001cd019e48010a0f000541010543010601000843017f0201000001946d060f03b648019e03f002b10112010c000000018402ba03812601fe4d4249480190483c0c010e00000004043300060a010107008104000d01010079022b01c268011a019a0190124e310a050200001500
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block106 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block105 (.nil))
      11 186 0x419019d01e92404d701cd01b4160f0f000569019204b7430601db01ba018d061848484847020e00000006b50f3d0901c14e71020821000955017602f12901b3180802d02101d301906c2202010e1400093e01010702000838017f0201000004f33a03c1096c01ea5301a235020a00000001b2222a4d7503af01a74701010a2500090d01102f01770202a801c00429602a2e0701010a051000052401060401090004040108008108000f01010071020000040470040200000c00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block107 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block101 (.cons rankNineBridge3FiveOnlycomponent_99Block98 (.cons rankNineBridge3FiveOnlycomponent_99Block103 (.cons rankNineBridge3FiveOnlycomponent_99Block102 (.nil)))))
      17 152 0x2e4038701d00801de019c03ea6c0c606c1c4f020e000000010300810000039b088140019703ec7201c20c04010a2e000d79017d02010300086301770202ac01d119665d0190400908050200000404040409000404091b000f41017102018e2b0c2466240401f460111f310c056d02044338782b03e2020108056b02052200060b0104046904010500060a01010600810400150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block108 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 219 0x7323530802cb4501c708100b000524014502cc0331140d3e019c7c0403020c0000002c3c028e01a7031c01f25a02c41f00056b010701d60801d00e033702990197018f011000091701093801901e01ed064803f814280c010c10000d018a01048a0181260502f30f018a2626030a000000019e615601f32402c46c01d9080000000f018e24018c02b7018a01ef1014010a3200081a01b70c48018301a101cb0a2321040a0e000b350101c901b201f30f421202cd6f6a6b2d01a803010e00000055165801e70904bc01e63f08000000010800812a000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block109 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 201 0x19b1c641506333801f8020b00050190016e01995624265301a740084008010c000000029719774801bc130185151d000a3d011b01232e0201c10d22018b060a0000004803974b065201c0560c0501c80a1e000a018e019001ef300101f702c94b01080c001c0101050401040409007602bd1c1b3902e8705c0c010a0000002b029801da018b01b801fb6c597f6d23000a1a015201a802aa01a14e0302b308039f01f30a11000d2901019e0401a4019a483f450d080c00091001020600810404090700100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block110 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 257 0x295065801b90730140c0e030a00000001970436300c0802040190464854261105011000000006029017163804039e1002010a0000000e0401c6018409031c01bc13027b490c46000f01ab01221d2d1a2e12090602c77105626c010e1000094b010801a801018401aa031e48300c080201e33f483b019903021000000001b7096c03924f280303ad6f6c01d5040c00000001f601ed3420321103b559374939000c41010e01ee02a901f2631e1e018d01f904ca0a00000002e903eb0c01d902d80f55541c5c0a0000001b4901b3029e11028703019703ac050a36000f2c01038c01b4019d01ab6a454901080d0007100104040404090004040909000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block111 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 325 0x1ab5701ac019202018301f91201800f0005590101b202ed7d03b1492a4d4779010a0000005c03f3740301b2029801c15401903612210005480106841a01d92e01d005e3019009080e0006010105019901092d01a201fb02d11b01a460101808310a0000007501d1367101cc01da02ae0601c22e02010c23000a120103008103000e01d201018702018a0e0184018178018302030805018302074a01ef01893936284038090a05040000260f5f0401d62702aa602f020a0000000e018201c129360d046713060a0000001c164857029f210600000004045200062701720e5d019b0d2501d7190800000001fa2f590c430c06063702993060220e3001102100093101216703af120c01de1d734305481e2a3611021000000002bc01c401019b6c08402b049501d8301927000c1a012a05a40f5e432704c11e18030f010c0f00160101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block112 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 328 0x1ce038202f40c08594003ab01d83501a348440301011017000e4d019b0100054d01f0038a5b028c01c705a5400845019346031100057201eb02c442061f541d6702c401dd18780190010e0000000017000901f9010e01ff01040401910401000001a02c7c01b6331a04904813000601810101e73402950c0601de494748482a1f45011100060193011941018d02d12d02c56c025807010e000501a20104793f01991f6e01db4867720a0d000b70010f5d0a01c10f039102b00191080000002c01f1090190012f0c0606615423018e0201907812050101140000002a03d701cc4102b402802f01fd48010a0000002c1f03802802fb4301807705050a000000210c0288457b2008041601de01c001c0500f010110000067000d320102f91401f202038a01ff4f6c018f01d86c010c00000001080081000000000107008104040925000c0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block113 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block111 (.nil))
      11 277 0x1c803ea192418082a038a444c48484d4101021000000001d00304ed02bc6f7e01e602dc0a0326000a01cc01040409000103008108000601c2010b01d80191027c121101c801ca03874f141c010a05018b0204e30101850286486a02d23d0190010a050400001c181101fd6b4b01fb019001840a02370005220103b302b401950802cb0f01010800000004892c6d1e01b6133060270930010c1f00094f0103cb08021c01e05901a17c13020a0000006a01e04b6001c3018f03c402dc0e1f000525012f4d04ca6101f603e501d8253b0d0a000000029c01b101ea0303d202a04e0c06010a22000a240108008100000000070006060100000107008104040909000c0101000189020000040401880402000000001000
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block114 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block113 (.cons rankNineBridge3FiveOnlycomponent_99Block112 (.nil)))
      14 269 0x18b7b2204a44101901004046603da01d801d848440301011200000001c64c03ef1302d502f401cb0101d4050a000000069b5b42028566069f17020800000001c040180439019401ac01ca0134018c3a018601b804020102125b000f2b0102f002c604a71808018103f51601d801d863034e2003021018000b0101090184019d0401000001f63f01e001b75b32714803cf01d85c110c000000038476028f443001d901a8019b6c01d81d500c0000006703ac0b6a3f03df097b543c0c3d00051e0108390109004104f03b02b1680b028801d0086408010c1300060e010700810000000007000611010195020300050c019404020300080c010189040104000501010004047f040100000800
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block115 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block114 (.cons rankNineBridge3FiveOnlycomponent_99Block109 (.cons rankNineBridge3FiveOnlycomponent_99Block110 (.nil))))
      13 247 0x4218081e02ff10040202d01a48018c03020e00000001ea01a40b2902e002ef1855080000007702a50169018401ea02ff0d08000000010500813900083c014979019a47018b01d7484601020a00000005bf01bd32191c4f6c5f0d1c0006018201080081030008019c01040409000404090700097c016b024702b6456b411b2d4840090a05670201ac256b0f1a120a01a10289050a0504000000006502060a3f1c3c0402020190253b310c056102030000142a714e180183019d0108000000322a020f0261112e5c055300050f01bb0856313307570101090005100101990c0626692952019a09010a0d001601010004045f040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block116 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 279 0x1f0876480f02622e40202f020c0000001b5b082f044c1e0308000000430223701e0b362b05250005620138028d2e090629300182632d36130c0000110011028201029c032d2303018f61018a05020a000000183355215d0c030301a33501d1081f000a40010801c1010e10028c3323603b6460010a00000002855001dd321211760d1900087a0133018d3b2e02335964303030010d000a3c0101ac01cd01be0a038d13721e04030a0000006e03c10402457e163a53020190490c00000002c420200f01b16b5709541e03040c33000929010e02a8105b04716964080102b10b07010e000000048002956601aa21546c1e000d180114038401930180106802c801080d000b14010404040409000404090900100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block117 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],133,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 207 0x1002897316024902b205306030010c0f000b01d8015902cd039402843a1806981c01860e00086e01050401040409004a02b101f9120c045103f101d8616b019d0c16000a01010c430104018d040100000402db1402025a01861001c0130005220101a4028d52236d7602ba190800000002a302e501ab77334001f33a019e011e000c450104355b01e30c080201f220101a1e282e02011000000003a929436d019701c0701001f81b09010c00000002c602ca027301c5019b0d01e806030a3a000d11010108008104000f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block118 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 218 0x2c96b04c301a901e47202d55401c45d10000a018b01054701a50401000002f35701970a620a024f03f102a10a00000007800402153e02fd6d019501ba2e07020c00000001042d00090a010800810300074b019b0200000404019a040200003a4701bb6a01f601ff029e030800000001ad01c4101101aa01f9029a04c6062b000550010f6c2c029f78370402c1091c0c000540010d3c010001000504010404090001a8540c04018f0a4a7601c56c01d86a02010e0000006343018502c701ee069816181a010a2900091001010700810404090700100101000100
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block119 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block117 (.cons rankNineBridge3FiveOnlycomponent_99Block118 (.nil)))
      14 356 0x40400804b02a301d406b06a02d86002ed0800000003a41f02d63d01904004020205fd1b480190490e00000001fc01ae2f01ad0289481004020204912f01c002a05e03100000001c02173c02ad236b01ad45026001c060010e590014029f01a704010000040400802403a301f601019a6601fe69026c17000701e8014101c8028f02a70203fa6901a710490a1000076c010801a901075a019d0100060f019c04020300054b0191010006110190010005110103008101a50500064601a40402000001f03f03e63c03b401d505b7170d130005430102d701a86c210a2601bd019c03b601b4100007410107690109390199020200056e01980402000034314c29019d5b3702ac04010a0000002501f401b46d6602a54801862a4c22030c26000b33010107008100050005040104040900028a02ee0b01902f0501ba602402cc02c4010c000000010800811e000a01010b0e018f040103000701010004040185040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block120 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 203 0x5a05103b330631090809000541013d312d18182f0d540180110a0000004a3d092c3202880b0e080000001702f2401e2b010401080000000f074001ae01d83609060301d85a02830a020e3c001101a1011a02ad019001d1106a19020b000653016b4e04032001d83b010c0a000544014302811d038b01a20193018c02b1134824010c13000d5d0102c6333701d8311501916d4901fc0a00000001f601d11f0801d501cd774602010a00000032018b15154602c20a01d06c02c50a3300191001010800810400170101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block121 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block107 (.cons rankNineBridge3FiveOnlycomponent_99Block106 (.cons rankNineBridge3FiveOnlycomponent_99Block104 (.cons rankNineBridge3FiveOnlycomponent_99Block115 (.cons rankNineBridge3FiveOnlycomponent_99Block108 (.nil))))))
      17 163 0xb0701cf660601a14c01c301d6030a0000003204fb01933c018f02cc01ca0d080000003502c503cf01d96b0198028e01af33010a003500140a011e6401270d6101ef295b020602010a0000000301b1053a018240200414090a0000000c08021d451917250b3e180901010e2e000a1501f16a039d0d6401cf1701080b00090d010108008104000c01010a19015702020515054341170908055302030f00090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block122 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 252 0x2e664f019401a70b0803080000006f3c0b2c020260171b2b332f1a000601ad013b68023534026201b40a030a00000001f109260610019f5d0f080000002a0701c3640193307a0d27060c010c2c001001ae01932f7528515f67714809000501930117028201db216b45040900052f0102d44c6b0b3002870199029a25018f01906d0c13000d51011f6004a6028702a735080108000000063356029f03b002018e36060d0a0000000a048a033d150183066c0e4801e90401010e0000002d03d20801850f3201b402f0080943000e1e0102a65901d94c019d02b801e202c303010a11000f13010107008104000f01010053020000040452040200000c00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block123 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 195 0x7030664449112c6f02cf490b000501b501cd029a02a61201f26a600b01010a0e000801c101831808020410038501852b271a0101b3250e0000000b018a03ca01ff02b601b201e107082400071901300301c102c07f0306aa019a01971102010c12000601010758011660017b0201000005a5690102af176d0764337d0194010c00000002ae5e0903037f0301fd316c018401c10c00000003d8243f01ee018a01ad6b2104010a000000010640000c0e010107008104000f010100040473040100000800
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block124 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨67,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 210 0x1864101dc0a2801f101d66e01b14404019048010e0000001101e77903b001e85b7c6001901818010c29000b6d0164048902a81101910c042d049701d64801d846030e000000028f05b10402eb2e038101d40438110a28000c0191010a3a01ad0100063a01ac0100063a010876012803ec1b0c0e0a01db4603b1310d000a3801163601052e0104040900540282018502d4063a039a02da2c070a000000010800811b000c360101a1020000040401a004020b000901010504010404090003c939272b09573b029a06010a1100100101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block125 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨67,1,false⟩],165,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 249 0x3101a802cd04d2018501c83304cc01b81000051001052e180225295903fb0392050a00000002f77c02b0480c080202bd03c56001f52c0c22000a5801c70d01ae08c04d02ae4801d335190a000011000c7f01bf04010000038f03bb4c69028201981e01d701011400057d01a4019702a2441816023305cb030d0014420101b1020300053d01b0040200005002fc36340203b16b0702c94e0c070c000000029401a26705ff423a02950a02010a2700090c01090100094501040401b1040100004803be23406f01b148029109070a00000001e10285380291041676010190310a280007140169049101d24401ea048c1419080d00120101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block126 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block124 (.nil))
      11 219 0x28802a002c401ce2008020205e7310281650201140006019301065207bc01a101a103ef2502ce48010a10001001d301bd04010000105f7a3701ae0702a4028846030a00000069064302d901f101930d4705dd01bc04010c00002a000c440111420119016204b0058b02920b01d7432406010c00000002921801c83c0802020a03ee4801d809023e0e000000002b000628010c4f01af04010000029601ea3c0603029c0e221f480190490c1600053301090001c10d01d659750f5601917e490a10000b080101080081040011010100040401a30401000000000b00
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block127 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block123 (.cons rankNineBridge3FiveOnlycomponent_99Block126 (.cons rankNineBridge3FiveOnlycomponent_99Block125 (.nil))))
      14 317 0x2c01bb04af03c102d701942802fb3919100006140103f2058a5d6b01af374801d845040e0006029f01071f01c30100061f01c204020005170100800404090001070800094901b50100060f01b40100070f01a50100060f01a404020300052b019702000004040196040200004504d7100239028b013a02892f0601a40c1d000d0a010108008104000c01a80173021e01f305041501fe0d010805710247065802391310340190010a056d026a43020501890403421b2806030c05060000386e21321d0401cd010800000007102a3f3c0192255313064900050f019540024b621b560101010a000000016a540b35075f020817000b37010801af1025060188352108000000420183302201870b271a1f2e02010c000000182601964c494235302c050a2c000f1a010404090004040907001001010004046b040100000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block128 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block127 (.cons rankNineBridge3FiveOnlycomponent_99Block122 (.nil)))
      12 259 0x4241370101a4142f0608000000580812354807018a60080000006848120906035e0e610b031f442b46021000000002b31d01983e2f292b0b0139000555012102850806025b05540c3f21610c0e000f01cd010a474702202848023b0b01480c000000090603076516074f6c014f0e0c030e1f000916013202dd18362b0e6c01aa2e010a0d000d01890101ee01a70802026b010e240e02800301010e0000007501930d1601fb3f1a13080000002629010301f01806032b446c6c185301011035000925011201f9126c01d84f1d29231608030c0000004701f10a01b10f0181061c000b2201105a0c040a1e45016c01a2181805020e000000020800811700110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block129 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 343 0x1876796a290290211c14050a0000006f01f42701b30190050229041202010c0000000189661d01f706043301a744590196360c000000029c76154d48120906031701c1511b01c00a561b06020214000000018002c401962f0608060282018002f00a070c000066001101ff01466d7a028c330283474d01f70c0005130102830e04c603038131028c019f03010f000c47010801bb01019c01b90102b201d601db211b2f6d0a000000327d0593050203b0496601dd250a000000071601bf01ce2c029603f804f839040a34000b200102d34d038c120c04020d124d01d1076c039317071015000b66015e2c02f501dc01a26d02e31601bd7f01a2090c0000003501941c7003cf042402bf716701dd6d0c000000038603e34301a801f50907029f01bf020a00000001064000080a01010800810400060f0104040404090004040909001001010063027a0185213d6c57060561020300001100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block130 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block129 (.nil))
      13 216 0x363f601810040202083028019029050102100000006502ac01145231560185302321000677010190019b302c0701aa730b25010a0000003a018e2f61123601b04771490a1e000a5801fc290b0e5002c91e0185080b000d018c013101a7555d637a1204019b490a000000301a01af02940a01da310f0801c810490c00000003b30f1c183f25432d018f01f301010c34000b4b01039c26029f01951c04812801c52c020a000000010615000c29014e592203b04002ea01ae37080c00060101050401040409000108008108001701010004045d040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block131 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 239 0xc02fc49022801896f4801c4150a00000003b0141018060202024f090187414801d205021025000e01ad0106040104090004e801d4390f01e65d7c22030136010c1300080188010801000c01880105110191040103000601a401018902000004040188040200004c74029b28018b0b02010800000001f701b50f1b5501b1062500073c012d4301ca3c024d7e27303030010c0000006f1301c7018001dc4101db4842070a00000001a759018a2406046001d51d121e3018190e35000c140107008103000f0101000187024a711a211501b61c0108050183023c0165050401a701970308050400000404000000002700
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block132 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 281 0x404040402d5777d02c15201df4201970811000701c2010701ea7556019b10040202029301fc0101c02f01011016000601e4019101c003941102a520039503980d000676010aa3088001b802b8364f284108000000059a2e0273019c38692d01c330737e0c20000f01010d6801e90100060e01075a01d504010000040402ac02ff3033650197029101b3040a0a00000002cf01d7545501ea02b1582018010a0000002a01bb6503cf4702e801f301b10c490a000000004000153101053401e504010000059a2a0401d90202b6010b25315f1817020e1700050d0104040900010800810800092601dd0100062601dc040200001f350185018f03bb0c01040811000c01010001d1030005080101d0040200000404000000000c00
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block133 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block131 (.nil))
      14 154 0x4040404090500080185019f01000611019e0100080185010195020006740194040200003503c75f01cc1a69423e0c050a000000049f021a1111032b01f801964206010c25000e0101050401040409005c64018b02fe16021104d1028a010a000000010800811a000516010700810404090600090101061501019302030005100192040200000404070005010100040401890401000000000b00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block134 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block130 (.nil))
      11 166 0x19a2f13046160027614050a000000481301a718018b460e420800000074272f0f01bc018e0226000b018e01240e3410554701d104040a00050f010302804d4548080e3101010b0008520101f1010267033b721501826507010c0f000601010820019b170d3502e401160800050e011a1b213802c201a2360900092e01029c0901fd03232103f0018f01090a0f000b180103c5580191174701bd018701080d00160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block135 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block128 (.cons rankNineBridge3FiveOnlycomponent_99Block121 (.cons rankNineBridge3FiveOnlycomponent_99Block120 (.cons rankNineBridge3FiveOnlycomponent_99Block119 (.cons rankNineBridge3FiveOnlycomponent_99Block116 (.nil))))))
      20 253 0xa01d50101080081000000006f02018f1a028101995c018c040108056d025c4a03a10101dd0306056b02050000101601b10c12455e01ee01010a0000004d01d0474c2801c94001800800000001dc2201f97f601001d46c6c6804010c58000d53012f202a0298183801c602c97218060e0005130103d317060303029f32170f01bf0a010c0000003f5801963a2019443028090a0000001a0e5a16020b1a019901824019570e030e33000d2901029b01bc040601e84f4207080c00093f01040409000404090008000c3a0169027c2f4a060202062801e2110a056702616a4f30390189240804010a056502052100080d01040463040105000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block136 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 263 0x19d0b0601c35c02cc06130d00054101dc2601980190018f142b1b08020d000c41010801f2011702b74f01e7790139030c0b000521014001cb3a3e04951f01b0070800000002b02f01d03c02c5116b01a336010a1e000c66018101be3d01ee01c80602c76c02be6f02020c000000018e04bb03821701dc680d1701220005750101992a2b183701a6240d050c040202a002e8360c0401010114000000355401d902a228040202a24e03930a2b000a01010a3d01d3031c01a71201961601f101e6720a000000028a0c3e01df0201da641401cc250a0000001137028802ee13019602bc6706010a3300091e0101080081040008110104040404090004040909000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block137 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block136 (.nil))
      13 357 0x1d701894c6c01873801830b000501c301272b3b21019122040398130b000502c30146018b01fc48018901e0018e48010e0005100101a87106820605625a09090b0005270104d81a04820a0b01b709540301b010610c0000002d01ad01822e0c01c001c4029010010a240011028601230a01981375465101b501ac010a000000202018018601b4050202c40701d16b020c0000004f023a02018c040e05a810090a0000000e4301ca01f73c0c03031801c002c4135946000501820101c71303a30801af0d01c2030c000c019d016c02b302ce5712034701a65701e502b4040c12000d01800104040404090004040909000b6a016902710c177708124001b80f020a0567024d1703107b0192032d1e3a08010c056502050000320f7e1004020260042c303030010e0000003601f32b6011031c010800000003a501ce102558474801c12b060a0000000b6c2b02b323202849085f001201010063020000040462040200000c00
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block138 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 205 0x1a10c0802040d01b1303902201d17020e00000002810e1902a830301b08010d0a2100094901450194028503242801d41d586348010c10000f01b0011e018d6771481d25044d2c01f14848490e1100091a010b018e010f7601019104010000140947154301d84c61080000003c382c5502022001db25010a000000346a01f3290502062a00093d01170c45133e321b453030240d0c0000003a01b00462052b010926610a1c000718010808433801a624120c0401da482559130e11000c010105040104040903000c0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block139 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 177 0x2002e62b01ce025e03ad3501d801d90a1000061801d162018d0285260d03b002b96c01d90a1000060101052301092701ab0100062701aa040203001c018901019f0200000404019e040200002c6c6b019c1c01ac01a015331900054f0101c0435302077001a007483c0c010c00000001980d6501c01002f04910073c10080c010e2400133b01081c012901a552272e02ba750f0c010a0d0005130104040404090004040900010800810e00150101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block140 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block138 (.nil))
      13 182 0x1f401aa01a101c21e0201b303ca0101c61201130006018901010800810400095401a904010000180e2a0181019c385801930389250a00000001ce53492902d301ab01840d080000007302c97901d534050e49040133000567010e63010e6b019d040100006d02c60192430801018602080000002e019901c006040226254a437e5b0c23000f3201081c0119173920244a019a4001d4050a0d00071c0104040900040409070012010100040401930401000000000b00
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block141 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 353 0x1fc672e02ee3610020201e901b905944911000501ec01cb028d04a5120c042d02fe02ef3c0c019024120c0501011218000714017b4c02d701c601d708d03001080d000c0194019b0100060194019a040200001702a702ec480b6902fb01f914050a000000039a01ca2101d301cf0e018f0160240c010c2900074e014d01fa25019001be4d02dd6801c02f01010c12000535010c82706b6d1c4d039903f508000000078a7101d7456a3f01bf01810280010a0000000283059901833203de02b918012f0007019c010f01960102870200050196010286040200000d7a03946d232c2f7124038001a8190c00000001dc01a30c060402b0018260474f280101010e0000003b01a801c7716e029301a00190029f020a0041000a10010900010800810600060101053b01fb040100002702e63b2e0a018301f00d354c0a13000511010802da0701b9202001c73a080c000e01010001eb020000040401ea040200000e00
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block142 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 201 0x5b03bb03e4537203cf01d94808029404010c12000726013201ed4d02a203975c1b1e01e7010a0f00066e0103008103000f01a201af04010000028b02f55f02f4082004942602800294060501010e1a000e7a01a1040100000c01cc6501e201b602060202a401fa01e2010c00000066039d0188040201d2586c7c01a817020c00002e000630018003ce7518100401012b02d701906c6c14030210000000010800810000028701f00a01e02977038001082a000509010102008104000f0101000404028b040100000900
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block143 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block142 (.nil))
      11 246 0x40400802e5201a301fe018a01960e04bb0302a10a000000141005a739019101b302b90b01d80c60010c00000002ba3103d00202f0018002b03e01020a00000002e10c01c9551004a002b061084d000c01ad0184039b01ec180802022801f801d840147f01910302101600094501693102a002930c0f04897002940d0a0f00062b0103008103000a01010528018d040100000285029302ba4401d52d2101d3081300064e010800810000000002830900054601028204020000127001ca019b420602a2028818010a00000067550801e824060302a20101b80801a301894e0502102e001001010001f1020000040401f0040200000e00
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block144 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],245,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 216 0x4042c04f0039b03840284029002920c02010a130005180101d6029701cf01dc4802a303c1797d5e48010c13000f01af0102b50200061101b4040200000103008102a7020c000501a001a604020000080e0236522a1a2503df2f100006240166592101c60193163004bf018d050a00000003b76a5403a0134f5166390f011f0005300104f0683f2b0d060303038a260190029f01010e13000b3a013d04921f02a834335d20080404010c0f000731010900019701f602e0472e05cf01836c03020a000000010400811900150101000404028f040100000900
      (by decide) ⟨122, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block145 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block144 (.nil))
      13 257 0x4d63101993f301004020423049b01d801ce062527400404011400000044431603de02d803991f01e429000563010901bb01073901bd040100000500060401008004040900039c01b005a74801c507019c0108140006018c01040081030011430197040100000404008069039d3101f0039d029d226c48010a180007230109000494028b02ee3701b302a1060e000901010d4501910401000066029b503e01d60246021e04a2775d04490e000000010800810000794c049b2402f201c202994f0c010a2f00063b0103008103000a260104040285040100002602af200804020197784330018d0328070101101c001001010001f5020000040401f4040200000e00
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block146 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block140 (.cons rankNineBridge3FiveOnlycomponent_99Block139 (.nil)))
      13 205 0x56d01bb040100003101f702a965019101f503b402220314000525018803c76401ab029008614843060a00000004ee0e01ca02ae01ef660101d903010a000000010500812800061c0103e80a02019261640406b626070a0e00083401106701ad04010000039a3001f301b4240c04022431039102b70d01a10101101c00074301090000000400054301af0100064301ae040200053b0104040900180448180604018357031f4a076501cc0b02101700110101050f01a10401000000000195020000040401940402000000001600
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block147 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block137 (.nil))
      12 204 0x5f4b043e265305050800000011270501c1062013000653011f2d180c0802100e1401840b020c0000000101ae022f012768021a000c7c010c0d050187021f181301d80b00054e01070b113407018e02029d02020a0000005202c1451c2602040119000a470102eb0e5f20018001a022270800000002880803c904010a283a08000000213460536f340e720c010a28000b16010b571101fc034e02b9300a000e300106a21b591e2602ee028c01b001820c06010c000000029e01a2019f01fd2f2202bb03082300180101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block148 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block147 (.cons rankNineBridge3FiveOnlycomponent_99Block146 (.cons rankNineBridge3FiveOnlycomponent_99Block145 (.cons rankNineBridge3FiveOnlycomponent_99Block143 (.cons rankNineBridge3FiveOnlycomponent_99Block141 (.nil))))))
      18 171 0x4040900010800810800053a01fd0100063a01fc0402000002d978018b44028501bc040108120005130124306f02b5018d487801b010010a0e000d640101ed020300054c01ec040200006201e03608075d0190028302de040a140007240127564e01a40182180c05010402d230070189240b01011217000b0e010901000e1401e304010300080101090c01d50401030005010100040401890401000000004f02000004044e040200001600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block149 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 167 0xe4846024838134e023e0a000000680d531101b102907e230119000501b20102be01b4180f1b0a02456b020c000c01a20142051201b8064915029933070a0000000b1a019f0d0c0303383401905b5603010e21000d1601010700810400051e011a0101050401040409004c01e437646c240c046f2d08028801d8070e0000002602c902940903d6683b070825000d1c0102913b028701e05002ac1a060c010a0f00160101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block150 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 381 0x1a201ed0e03f801c601b701029c120f000501860103c302806c7f045502d101cb531a0a00000051191b01e14501930f030501fa05cd010c23000b019e01090001070081060009019001950401000060544024220901b36a02049c501d0c0000000487064d480801c0532c1e490a0000006d344302a5411f3101b301d86d0a0000001401b116455d50039302920e0145000501c201d501ad3201a91f02d3220101020a000010000c01d4018f2402c66a018902a901d52216019d06010c1200087a010801000a01ba010501bf018b0401000001b501bb044b2201a00901821100067501019d2f0f5802970c5201b90800000001b12804023b0c103b30601c3c08010e1f00092a015c01b82f47018248019001080000002a01ad19029e020401d4034c0189018a070c21000a4e01967701e8592b0180038f2a0c190a00000002a84c292f01ad1e01b35216031e000815015d0285150c4906e102ef091b010a000f000a0e0102070081040009010100018302000004040182040200000e00
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block151 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block150 (.nil))
      17 324 0x5091001b80201904109331348490c00000011018901a0384a0d0181019039070821000521013a6c016202b1028e7d490800000001ac503a1b01ab01b50b34040602010c1e000d01c00101f82102b1095601d11401d849240a0000005901a701bb5202018401d13d663c0c010c0000003302b20c033d0601986c5319302d0f6d36000b1b01a01902810401d00a22266a1b0b0741490e11000961010201c301c11768020202c41b01e62a1a0c000000783801cc0a02e70601dc01977603b10a0000000601b7029f5f01e304019b02ea14030a00000003b31202e44502e101d029390800000004be3901d621274c4f029503025700094a0117570101810401000029241f60180c0801010260301e1230240a0101011400000001aa55740187034b421e060d2a000a15013e7d2a5a01ad48483501130a0c0014010100040479040100000800
      (by decide) ⟨46, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block152 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 114 0x10200810400050c01ed04010300093501db040103000d1d01063601c9020200051801c8040200000404040409000404090e00073c01040401c9040100005101a3024a460107285f020a140005100101a1250801de5d0612010a0006110108018501c21d124b019b3e080c00140101000100
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block153 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],207,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 209 0x4040293040100007b02b0290a300c080202fb7f01c0150101010110000000246a08bb0194062501ae27032d000501800101972002d21a6001eb01977e01a25f0110000a019c010a6901fb04010300075f01f50401000001ff5101af4045060322028d01cc01c01502020e00001b000d340101e30200060d01e20402000001f7020800052201f604020000048d432b0802ea3c471312010a1200050a01090100072b01040401e30401000004040404090004040900450380019f01ea1c796a02c401e73009010c2400140101000100
      (by decide) ⟨103, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block154 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],357,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 226 0x54001f504010000028f1d02bf04536d6e0396038c310a0000003c01f371019d01e40a0203d201ce14028c010c2a00090c01080101054001ab040100002701fb515b7d160203d601fa01120006500101c7039a2408020202d001813f3d6b190c000013000d01810104850200060d0184040200000491070005290104900402000001d75001f2019001c902911e01c016030a17000c4b01ed0100062501ec040200003a03bb223d0201f75a70601e02010c14000a2601bf0100062601be04020000164e535e02e21f014715050a11000c01010003a5020000040403a4040200000e00
      (by decide) ⟨178, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block155 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],357,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 338 0x601c62b1c07a903d3365a240c180e000718012302cf03ea02018903db5f019f01d63c0c0112000a019f01070a01c50401030006430105990401000002fa060221019401b151024901ce01f0011700066e012b038d1103b20600052d0188028634019001f0010e0a000d0101055b01c70401000001c46601d334601810040202d0382a600190181402031200000001c401ac19300705f57c09082b000717016d2a1001bb4901f53004c06022020d0c0000000014000e46019d01000646019c01000846010404008001e202ed0f7001f301d301b301e7540d0a00000001cd5a02996a01ac01ca03f14f49180a2800090101053401a30100063401a2040200052c01008002e101a62406041d018d6901a12e6001c04c080c01101800052501010700810000000004890a00050d0104880402000003d50800061501d4040203000901010003b9020000040403b8040200000e00
      (by decide) ⟨178, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block156 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,2,false⟩,⟨41,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],451,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 211 0x19e01f70192484a5703a702df49490f00067501099a06a501d603c801dd0202b33a080f000735010c6d0105e1020300050a01e00402030006180105b104010400051001040103008105000b4e01d9040100003f765a7e1237797a02966030010c00000001871c1503c2592704f24e3e030a240006010105040104040900010800810800120101052101ab0401000005000604010080040401060081080006310104b30200061301b2040200050b010080000004970600050d0104960402000003e1020000040403e004021100090101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block157 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block152 (.cons rankNineBridge3FiveOnlycomponent_99Block153 (.nil)))
      12 282 0x52401a1010005019001b706910402212a02d402af02e9020a0f000817019b01000617019a04020004000b01f601028102000613018001000601d901008000000283020700054201820100050d01fd0100062b01fc0100054801050081040409060010018401e7010007018e01cf0100061d01ce04020300066b01028f0401000001080081000001f90e00060d01f80402000001f30700066401f204020000160101c0181004023a1901cf30018e01020e0000001c01845001810f02a8107848490a0000004e6302ac06029c01c022050837000d0101070a01df040100000500050f01f304010300051f01e10100061f01e0040200051701040409000404090000000a0006110101cd020000040401cc04020b00050101000100
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block158 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block157 (.cons rankNineBridge3FiveOnlycomponent_99Block155 (.cons rankNineBridge3FiveOnlycomponent_99Block154 (.cons rankNineBridge3FiveOnlycomponent_99Block156 (.nil)))))
      16 277 0x40400800000069308000508010692040200000600080401055901835e1f03c507261b10040203e202fc02030e0000000905d401c702f9370189144a02010a000026000601c60105008103001001d90104cf0401000006000c3701052201008001f922048801ba01a902ba632a36010a0000001500071e01f30100060d01f20402000003c30700061101c2040200000500051501a90100061501a801000a1501000003b10400061301b00402000001080081000003990d00056901039804020000420301a2095710080402018260160a253b100e03121b00051301100804020a4e2f1e3b02019e030c000f00052f01874c713c4c350607001c010100040402e504010000000001b9020000040401b8040200001800
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block159 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block148 (.cons rankNineBridge3FiveOnlycomponent_99Block135 (.cons rankNineBridge3FiveOnlycomponent_99Block134 (.cons rankNineBridge3FiveOnlycomponent_99Block133 (.cons rankNineBridge3FiveOnlycomponent_99Block132 (.cons rankNineBridge3FiveOnlycomponent_99Block158 (.cons rankNineBridge3FiveOnlycomponent_99Block151 (.cons rankNineBridge3FiveOnlycomponent_99Block149 (.nil)))))))))
      22 339 0x5a500c3b2101e51405080000003f01780c080202022c1a4a02018a030e0000003709454002023e522c1c3c0b01010e00000002ac01c201042f0d0c3b0007380107028c011216492030019449080000000101ac04282002390f6f2001010c1a000712013901824408019140070108000000000f000f01b7015d0100055c015c04020000039e1f02f101cf4a04021f0c1805d74801d8301702100000004302dc018858068a02ae01019048010a2e000774013b029f04fd420e05cb181902be4602010c11000666010300810300065301028f0200050801028e0200085c0101f30200064b01f20100064b01040403943e02fd6b6001b701ac0c08010a00000001080081000003e34820080402024102c2018d64018803020e00000030000c490101ed020300051001ec0402000004040700090c01d701000a0c0101bf02000a0b017f0100080b0104044b040105000b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block160 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block159 (.cons rankNineBridge3FiveOnlycomponent_99Block97 (.cons rankNineBridge3FiveOnlycomponent_99Block69 (.cons rankNineBridge3FiveOnlycomponent_99Block56 (.cons rankNineBridge3FiveOnlycomponent_99Block55 (.cons rankNineBridge3FiveOnlycomponent_99Block54 (.nil)))))))
      22 189 0x3c22018506020f3d6968040a00000034081c08019b0202464901781701010e0000000197091e1920665209082c000b6101753630200804020219103730151b38180c020102140000006f32023550300b302e030a000000204001bc7f3709635e02010a0000001001de5e3c6c01e301020800000001a2593c051c031d01db58310a5000060101051801061e011931670d272103fa019047020a00000004040000010700811800120c010108008104001417014702010300150101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block161 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 87 0xc1901018902010400062c017102010004001226010201000a26016502010300060f010d3b01040409000104008108000a26010ebc90c4fb0111c303dc0404008908bc9c810102cd84109a040400891c000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block162 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 48 0xb010110220104040903000b0f0101040081040008010108160102abe3a10102ddf210ce040400890e00070101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block163 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block162 (.nil))
      13 74 0x146001850201000001070700090d01061201092401040100054101080100104101040404040400091d019502010000790201000900131d01010600810000010200810a00120101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block164 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 60 0xc0101111a01bd020100000191020109000c01010a1b01010602000c15017f020100000000010809000c1201040409000107008108000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block165 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 61 0x404008004000928010200810300050a018d02010000000007000c29010404090300090d01010402000c13016502010000010800810900090101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block166 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 54 0x40400800400060f01b5020103000c1d010600810300090d010404008004000c1b01010700810400080b016b02010300220101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block167 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block166 (.cons rankNineBridge3FiveOnlycomponent_99Block165 (.cons rankNineBridge3FiveOnlycomponent_99Block164 (.nil))))
      19 91 0x4040080040400800800092d0106008103000c18015d02010004000504010404080300114d0101a1020104000d380104040903000c280129b8dab1970114be04820404008904f7ce95010385a911c3040400891c00170101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block168 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨67,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 115 0x40406000701011114018f02010000000007000c10010107008104000c57017d02010000010400810000010600810404090001080081170008340137efc4a28b0115db0491040400891c85a4f8b28f010da7039e0404008903b9dc87d101039cc81285040400892c000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block169 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block168 (.nil))
      12 68 0x60c0101df02010000040400800a00070c010200810300090c018d020103000916010801000816010404090300090d010104008104000a0d016502010300090101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block170 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 36 0x722010d1301090100101401040400800400060101131701010600810400120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block171 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block170 (.cons rankNineBridge3FiveOnlycomponent_99Block169 (.nil)))
      14 43 0x100061f01080e0107008103000a1401019f02010000040400800a0010130104040903001f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block172 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 70 0x100063101000100155201114a0101e90201000004040080010700810000018d020114000e2501061401010800810400080d01040404040905001001010067020100000600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block173 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 71 0x72d0101d5020104000e01010523010701000b2301090a0180010008290100000000010606000f2d0112200104040900010600810000010800810e00110101005f020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block174 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 71 0xd2b01028102010400061b010404090300054401112b01008002001014010107008100000600112601061201010800810400060b01040404040905001001010067020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block175 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 71 0x7010009300102af02000826010c0101104601028d020100000404008004040900010700811200061301019902010000010600817b02010d000e110104040903000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block176 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 62 0x70a018f020103000a15010f3b0100800404008000000009001d3801131b0104040900010706000b17010b0e010800810300090101000181020100000700
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block177 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block176 (.cons rankNineBridge3FiveOnlycomponent_99Block175 (.cons rankNineBridge3FiveOnlycomponent_99Block174 (.cons rankNineBridge3FiveOnlycomponent_99Block173 (.nil)))))
      21 121 0x40400800400064a01008002001001010504010404080002a50201080006230101b3020104000a0e010106008104000d4e0104040080040409070005080171020103000632010584e0e1930118d404b40404008908d6e4990103d4c0139d18000610010cc1c5bf0102c0c70ff3040400890e001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block178 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block167 (.cons rankNineBridge3FiveOnlycomponent_99Block161 (.cons rankNineBridge3FiveOnlycomponent_99Block163 (.cons rankNineBridge3FiveOnlycomponent_99Block172 (.cons rankNineBridge3FiveOnlycomponent_99Block171 (.nil))))))
      20 134 0x281a2ef010191ca08dd0a000852010404008004040080080005010105440109000200095d01060100106501650201000400050401040408030008380198a4bf01569a07a5040400890404070000000404000000006f02011b0006140103c8a8970102b6ca0fd3040400890000000012000508010301000608010104008104001b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block179 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 147 0x58b0200091f010818010d2801f102010000040400800900050a0106008103000710018f020103000c170101080081000004040404090000000e000c5a0169020100003298d7c5011bb904d30404008905e3d2b7010489c514a41c00062e0123a3dde10102e4ec10e30404008901928895a50101dadb0d91040400890886ada19b0134fc8c4992040400892c000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block180 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 45 0x607010913010f2d0100800404008006001014010107008104001114010404090300210101007f020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block181 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block180 (.cons rankNineBridge3FiveOnlycomponent_99Block179 (.nil)))
      17 72 0x711018001000701010624010606010404020012520102b502010000040400800a00050c0108008103000c1c010b0e01a501000c1401010700810000018302010a00120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block182 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block181 (.nil))
      13 56 0xa20010818010a3f01040100053101040400800404008001070a00050d010a0a01070c010800810300080c01019f02010400260101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block183 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 81 0x200061d01062b0111f10201f13102ec1401da1028010805021100062c01072801800100063a01143b0102b1020100000404008004040c00060a0101cd020104000e11010404090300130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block184 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block183 (.cons rankNineBridge3FiveOnlycomponent_99Block182 (.nil)))
      17 57 0xc54010404008004000f3b011722010a01011622010804010404008004000b01010b180101a5020100050005040104040803000a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block185 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block178 (.cons rankNineBridge3FiveOnlycomponent_99Block177 (.nil)))
      16 81 0x40404040800040408000a00061e010a1a010a1d01059f020100000600060401008004040404090008000b0e01e701000816010508010700810000000001a902010b000c0f010404090300190101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block186 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 127 0x61e01061a010404008004000a310104ab020100000404008004040107008110000d2701071d0107008103001701010806010108008100000007000a44016bdcccaf011efa04f8040400890481f18d0104cc9015c51700061f0112fed883010392b311e804040089019b8881d9013bddd24dd5040400891d00090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block187 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block186 (.nil))
      14 56 0x20008140108180108e702010000040400800404040400801000171d0104040107008100000800171b01010800810400160101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block188 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block187 (.nil))
      16 77 0x5ba902000508015ba804020400052c0180040404040080000009001a2a0102d50201000004040800052c0107008103000f01010b0e010404090300050101060a0101b502010400050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block189 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block188 (.nil))
      14 79 0x61f01061b010a010105040104040800000006000606010404008004040080080008180103ad020100000404000000000c0011130104040107008106000b0101080c0101cb02010400070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block190 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block189 (.nil))
      13 50 0x2000e120108b702000618010404008004000c22010389020100000404080006010105040104040903001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block191 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block190 (.nil))
      17 82 0x400125e010ad3027b0e17742c7c1d0302030a0502100006160108000404080500061801044fdb0404000726010c280104c7020006100108140103b7020100000404040400800c00180101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_99Block192 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 142 0x6260107220180000003000516010d230102f1020100000404008004040c00071101e70201000005000c0f0108008103000b5f01019affc8930121ea05950404008905e0d5e9010582ea16c21800061901040403d701a6008204eaec97c70103b7ea12d01300061f015df491bb01028dc90eca040400890edab4fbc50141a4ee519a040400891d000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block193 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 44 0xb11018001000b15010080040404000f1f01040404040400092201c3020103001d0101000295020100000700
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block194 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block193 (.cons rankNineBridge3FiveOnlycomponent_99Block192 (.nil)))
      15 63 0x2000c04010c120104ab020007160180000003000b1201a501000612010a130102810201000004040909000701010a0e0101e302010400090101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block195 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_99Block194 (.nil))
      16 104 0xce5020108000918010b4201eb0100054c01071701080101050401040408000400060c01000013cf020106000515018004040300090101081401081e010391020008280104040903000509010108008104000801010a0e0102cb02010400090101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block196 (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,2,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons hcut03 (.cons rankNineBridge3FiveOnlycomponent_99Block191 (.cons rankNineBridge3FiveOnlycomponent_99Block185 (.cons rankNineBridge3FiveOnlycomponent_99Block184 (.cons rankNineBridge3FiveOnlycomponent_99Block195 (.nil)))))))
      24 103 0xbb0f8d99b010f84029f019604040089040406001400060c010830010a0e0109f3020010410108120110dd020104000615010404008004000f1f010080000002ed0201000002e502010e00111e0104040800040408070014010109040104040600000000000800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block197 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,2,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNineBridge3FiveOnlycomponent_99Block196 hcut02 hcut03) (.cons hcut01 (.cons rankNineBridge3FiveOnlycomponent_99Block21 (.cons rankNineBridge3FiveOnlycomponent_99Block160 (.cons rankNineBridge3FiveOnlycomponent_99Block50 (.cons rankNineBridge3FiveOnlycomponent_99Block23 (.nil)))))))
      23 28 0x10600810400061001040402002e2601010800810400250101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_99Block198 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,2,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNineBridge3FiveOnlycomponent_99Block197 hcut01 hcut02 hcut03) (.nil))
      7 65 0x26e6efd5e927f1c001c4850c00092a010eaee2f8ff18eda50193ff0405008904040600001682f3c8b220968901b2cc24e00405008905040428000a0101000100
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
end

theorem rankNineBridge3FiveOnlycomponent_99_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨37,2,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNineBridge3FiveOnlycomponent_99Block198 hcut01 hcut02 hcut03)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (37, 1, false)] 39 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false)] 39 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (37, 2, true)] 39 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false)] 29 5 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  exact box_closedBelow_iff_raw.mp (rankNineBridge3FiveOnlycomponent_99_closed hcut01 hcut02 hcut03)
