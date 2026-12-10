import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1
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

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1849,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2130 0xec52b9b09860985f08caadf06d18df7fd9b0381fad9b8f501e7c9cfa29379a6c7ffcd3791c3d1a3218ac297950b83c0dd870abbccaed509dfad878f03bec48fc7039fe4ad8501bfafbdc371b2d28d3bb2f49354000501d80199c2cb03000e01d801bac7618adb2bddc51edb9b12def90ca0e5069fd314000501d8018b01000801d801c501001a01d801af0101000004020201170111020a101a1810220e0000000b030302220c086c1e110718100701011028000b09fd01cb2ba109860989cdf786d106d3ecacd1d5038399fd829b01e8a997e7dd79d8cfc2c337a8a492cd219895d7fb0b88879da90abff598bb09e3afe8a103bffcb2e903a18ff88b01bffebaad71e1b8833bcbb5dd52000501b301a09aa503000d01b30194f7e9618adb2befcb1edb9b12e6d70ca0e506a29d02e5b101dae51b000801b301cb01001a01b301a7010103000701b301a302000ecf2ba50986098c8cbe999d06d5d5fab4d103848494dddf01e8e8f2ebb979f9ff99e737b7b9e8e921a1a2d8bf0b8b8bc8950ac2e5deff09e686fead03c0f79fd503a282aa8f01c0b38dc97280d1a73bdbe1b956000501b301a4d4e103000e01b301a0d5618adb2bfbcf1edb9b12ebeb0ca0e506a3f914000501b301a101000801b301cf01001a01b301a201020300060b930110a102000ed12ba70986098dabe1e2c306d6cae1a68f0384b9a0cbc101e988e0ada77a8ad785b937bf84d3f721a5e998e10b8ccdddcb0ac49e82a109e7b2c9b303c1b4d68b03a2bbc39101c0cdb79772909df93be3f7a757000501ac01a6f1ff03000e01ac01b58b618adb2c81d11edb9b12eeb50ca0e506a4e714000501ac01bf01000801ac01d101001a01ac01a001000508ba010ed52bab0986098feaa8f58f06d8b4af898b0385a3b8a78501e9c8bbb1837aac86dcdd37ce9aaa9321aef699a50b8fd288b70ac78ec8e509ea89dfbf03c2afc2f703a3adf59501c1828ab372afb79d3bf4a38353000501af01abacbb03000e01af01ddf7618adb2c8dd51edb9b12f3c90e000a01af01dbfb02000801af01d501001a01af019b01010000109902000ed72bad0986099189ccbeb506d9a995fac90385d8c494e701e9e8a8f2f17abcdec8af37d5e595a121b3bcd9c70b91949ded0ac8c6ec8709ebb5aac503c2ecf9ad03a3e78e9701c19cb48172bf83ef3bfcb8f15c000501af01adc9d903000d01af0195f2ad618adb2c93d71edb9b12f6930f000a01af01dc9902000801af01d701001a01af019801020000108d02000ee12bb709860997a5feacf306ddf198b1ff0387e1ffb9d101eb87ccbc977b9095e2c937fbdbace721ca9d9af10b98df88fb0acfe09cb109f28fa1e303c5a089bb03a6858ba101c2a08487738d838958000901af01b8dbef03000d01af0196d8bb618adb2cb1e11edb9b1383850f000a01af01ddaf02000801af01e101001901af01108c010200000fff02000eed2bc30986099ee1d3e4d706e3ae81daf3038aa0c6cc9d01ecc6ddc7ab7bf4a4e8b538a99cafbb21e5c49cbd0ba1ec89bf0ad8b1effd09fa94e48703c890cfff03a8dca1ad01c3bdfddb73eacef559000901d801c68ba303000d01d80197d2ff618adb2cd5ed1edb9b1392c10f000a01d801dee302000601d801200eed03001a01d801fe010200000711012d02130617190f060303020e020316000516011001020401181102051404430203100305011213000a05cc010ef32bc9098606e68cb6afad038bbfea95c301eda6a68cf57ca6acabab38bffcf0e521f397dda30ba6b2c9e10adcdad9e309fe97c59903c9c8f3a103aa87ecb301c48cfac57499b4eb49000901a901cce2fd08abf5e907000a01a90190a1618adb2ce7f31edb9b139a9f0ca010000805c601dfbd02000801a901f301001a01a901f7010100000ff102000ef92bcf098606e8eaeb83e7038cdf8ddee901ee85eed2bf7cd8b3eea138d6ddb28f2280eb9e890baaf98a830ae183c3c90a829aa6ab03cb8196c303abb3b7b901c4dbf7af74c89ae152000901a601d3bad708ac9ed507000901a60198cdc3618adb2cf9f91edb9b13a1fd0ca1a112000701a601e09702000701a6010ef902001a01a601f001020000000f8b2be1098606f1868981950390bcf8badb01f0a4c8a39d7deecab783399afef68d22a9e5e0bb0bb8cccae90aedfe80fb0a8ea2c9e103cfaa80a903afb698cb01c6c8eded75d4ccc34f000901ad01e7c1e508b6a59f07000a01ad0185a9618adb2db08b1edb9b13b9970cb08311000801ad01a501000801ad018b01001a01ad01dd01010000010700810fdb02000f8d2be3098606f1faeff2d30390f284a8bd01f0c4b5e58b7dffa2a2d539a2c9e19b22aeaca0dd0bba8ee09f0aefb6a49d0a8fce94e703cfe7b6df03afefb1cd01c6e397bb75e4999556000901ca01e9df8308b7b49907000901ca019a99df618adb2db68d1edb9b13bbe10cb1d512000701ca01e2c302000601ca011f0f8d03001a01ca01da010200001d04021319021b172e06090702040e00000007030e06311502013408050502010e26000a02c7010f9d2bf3098603949ae396cd01f2c3a1f3fb7f84e0ffe539dfa0ba8b22d2e0a2ed0bc6a08bcf0afaf8bead0a9aaaed9703d3d2ea8f03b3b8f9dd01c8b5e4ab76e0fea543000901a001fbc8f308c0abe907000a01a001bd8f618adb2de69d1edb9b13d0b10cbee511000801a001b301000801a0019d01001a01a001c901000501a0010f9f2bf509860394cfef84af01f2e38fb5e97f95b8ebb739e6eba59922d7a6e38f0bc7e2a1850afcb0e1cf0a9bd6b89d03d490a0c503b3f292df01c8d08df976f0caf73ab3b8df1ac5f6f110fde69108c1bae303e5b5c702a3a091019bd1c5618adb2dec9f1edb9b13d2fb0cc0b706929f02e5b101e4d170a933871ed11e0f9f0a9b09c10983038101e701a5694d372321150f0b07050301130fc70101019d00310101000100
      (by decide) ⟨924, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block0 (.nil))
      29 1945 0xdcd2aa309861f83e4c5f4df12cf8990acb908bb9bb5fcf7069aaddae49302e98991fefd01d8d2a4b2cb71bdb1c59533cab9b6db1ef9bc879d0aa8bed7df09e59beadd098ef5f0a703a1dece9f0384fcd08d01b383fcfb71f6f2b73bd6d4a960000501b501a3a2d103000d01b5018af19f55e5c328f4cd18c5fb0c001401b501cd01001a01b501df010006039701d32aa909861f91bccd9b8112d7a4aea9e708bef9a0d8e9069d8c8fb8cd02eaa8b5c8a301d9b1ecf89571efb9888b33e199f8851f878fc8830aad85988109e9c4d4c30992f8d1b903a396f1c10386a89b9301b3d2f9e572a993a95a0009039701aab9cf03000e01df01aec155e5c32986d318d0e50b001404e101d301001a01e201d50100050db7010c031a071a28010d0c270103060e0000000c170d06180e0a130401121c18030e20000b04db01d92aaf09861f9f94d4c1a312dfbfcca79508c2d78bb4db069feac48d8702ebc7d991c901da91b5bddf72a1c0cb8133f7fab9af1f94e388e90ab1cbd8a309ededbea90996fbb2cb03a4cf94e30387d3e69901b4a1f6cf72dbb49b3c8ba7c55e000501b801b1d0cd03000d01b8018bebe3618adb2998d909001a01b801d901001a01b801cb01000604d501df2ab509861facecdbe7c512e7daeaa4c308c6b4f690cd06a2c8f8e1c102ece6fcdaef01daf0fe83a972d3c88df7348edafad91fa2b6c9cf0ab69298c509f296a88f099afe93dd03a687b8850388ffb19f01b4f0f3b9738dd58d5a000901c701b8e7cb03000d01c7018ca985618adb29aadf09001801c701220ddf03001a01c701050da501090118050d0204690f010a00080bdf0111a502000df12ac709861380acc49ccd08d1ceb6a4a306aae496deef02f0c4e7b6e101dd8fd7d48773e9ded6d934d2fcbed71fcbb18c810ac3e5d9ab09ff90e5c109a786b79303aab0a1eb038d8292b101b6dde9f774a4b7e359000901d601ceacc503000d01d6018de0eb618adb29e0f109001a01d601f101001a01d601a401020000233d01231406040b01010a0000000101282408211f0c070401010c20000a0a88010df72acd09861388c7e299fb08d5aca1809506adc2cbb3a902f1e48b808701ddefa099d1749be699cf34e9dd80811fd984cce70ac8ac99cd0a83b9cfa709ab8998a503abe8c58d038eadddb701b7ace6e174d6d8d555000901b201d5c3c303000e01b2019e8d618adb29f2f708001a01b201f701001a01b2019b0100050a88010dfb2ad10986138e84cbc2ef08d7eae892e106afac9996a502f2cea2dbcb01deaefb9dad74bd95f0f334f8f2d69d1fe291cdab0acbb0c4b90a86aa95eb09ade0aeb103ace3b1f9038fa08fbb01b7e1b9fd74f899a155000901b501daa89703000e01b501c6f9618adb29fefb08001a01b501fb01001a01b5019501010000119302000dfd2ad309861390e38097a908d98a8bdc8706b0a18087e302f383aec9ad01decee8df9b74cdeddcc53580bdc1ab1fe6d88dcd0accf2d9ef0a87e2b98d09af8bf9b703ada0e8af038fd9a8bd01b7fbe3cb7588f9c75e000901b501dcdac103000d01b5018edbaf618adb2a84fd09001901b5010dfd02001a01b5019201020000118102000e892adf098613a199bc928508e0c5e193eb06b5dde9b0d702f5c1f5dbf901e08df9eaaf75b1fce2b135adfec3ff2081ff8f990ad5ffdab30a90b48cd909b791bbdb03b091aef30392b0bec901b999dd9f75edbbab5e000901b501eb88bd03000d01b5018fd5f3618adb2aa98909001a01b5018901001901b50111800102000010f302000e932ae9098613aef1c3b8a708e6e29382a906baa5ebe88d02f7cbb180e301e1ad9db3d57685b3fccb35d3f4dbc52098dfd0c30addcac5c10a97cdbd8309bdebb2f903b2c4bf810394cebbd301ba9dada576c19ce93ab3b8df63000504b701f7848f03000d01b20190bc81618adb2ac7931edb9b0c000f01af010804b7019301001a01af01f201020000000e9f2af5098613bfa7ffb38308ee9de8ba8d06bfe2d5918102fa89f893af01e2ecaebee976e9c382b73681b5de9920b486d28f0ae6d7c6850aa09f90cf09c5f0f59d03b5b585c50397a5d1df01bbbba6f96f8aa1f73ab3b8df5f000501b201f6e0f703000d01b20191b6c555e5c32aeb9f12b6dd0c000501b2019f01000501b201b701000801b2019f01001a01b201e10101000010d702000ea72afd098613caa1d284eb08f39af6dfa506c3b5f0d6f902fbdea7cab701e3ebe4c6a177aca2b0ff369fe18ad120c6a0d3970aece09bdd0aa6809dd709cb9fa1b503b7aadf9d03998ab5e701bca4cdb16fc8d4bf3ab8aca11ac5f6f10ff88c896a000d01d30192889d55e5c32b83a712b8a30ca0e50692e102e5b101d6c918000601d601200ea703001a01d601d601020000053f091401032d09060902020c0000001406133008090a1a0f0a0a20000a01b9010eb72b8d098613e094f7a8bb08fd9593a9d506cadca7e2e902ff8786b8c701e5ead0d59178b1e18e8f36dcb7e3c120ead4d5a70af8f1c78d0ab1c2b7e709d5fbf9e503bb9692cd039cd3fdf701bdf79aa170c5b9cf3af9db911ac5f6f11089f5f908abf5e903e5b5c702a3a0910193abcd618adb2bb3b71edb9b12ccf30ca0e50699d102e5b101d8b970a933871ed1210eb70a9b09c10983038101e701a5694d372321150f0b070503011310c1010101af00310101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block1 (.nil))
      27 2328 0x13d702000cd329a909861cedbbb1c08111a88a848ce707efa7bc85e905e2d8d6d9cd02cfe2bed7a301c9bb8c819569c3c39f8b2ffbe4b1851ce3efb78309cbfabd81098db383c308bd938eb90384bbd6c102e9dbda9301d983e9a569f980a95f000501b50180c5f303001201b50193c155e5c32685d316e9e50b000801b501b301000b01b501d301001a01b501d601000604b601d529ab09861cf283b3f7b711aae8b8e1a107f0c6dfcf8f05e3cdbdcb8b02d097cac58501c9daf9c38369d49b8add3083af9c931ce8b5f7a509cdbcd2b7098eeba6e508bebed9bf0384f98cf702ea94f39501d9a691f36a89e0cf5a000501b50185b9b503001201b501a7f755e5c3268bd516edb30b000701b501a1f502000b01b501d501001a01b501d101000604b601db29b109861cffdbbb9dd911b383d6decf07f4a4caab8105e6abf29fc502d1b6ee8eab01cabac288cd6a86a2cdd3309a8fddbd1cf689b88b09d28392d909939490cb08c2c1bad10386b1b09902ebc0be9b01da8d8bdd6abc81c15a000501cc019493fb03001101cc0181e59955e5c3269ddb16f89d0c000701cc01a3bb02000b01cc01db01001a01cc01c30101000002062b06061d0d08101817020c12000704ba0113ad02000ce529bb09861d96c3c7b2e711c0dbde84f107fac0fc99bf05eaf3f4d6fb02d3c0a9b39501cbd9e5d1f36ad9d9e7ed30c085f5831d8ce9f9b509d9cdfde7099aadc0f508c99bb1ef0388e4c0a702eddebba501dbb8d6e36b8fe2ff5f000501b501acd5c503001101b50182cba755e5c326bbe5178aa30c000701b501a68502000b01b501e501001901b50113ac02000510a5010cf929cf09861dc493dfdd8311dc8becd1b50886f9dff6bb05f483f9c5e702d7d39ffce901ce98ace4bf6c80c89ca1318bf2a48f1dbaaafc8909e8e3d48309a8e0a1c908d6cfa0ab038dcae0c302f29ab5b901de8fecef6cb7a5fb5b000501b501ddd8d903001201b50197c355e5c326f7f917aeaf0b000701b501ab9902000b01b501f901001a01b501ff01010000000cff29d509861dd1ebe783a511e4a78acee3088ad7cad2ad05f6e2ae9aa102d8f2c3c68f01cef7f5aa896cb2cfdf9731a2d2e5b91dc7febcef09edaa94a509ad898baf08dad281bd038f8383e502f3c680bf01def6e6d96ce9c6ed61000501d001ecb39f03001201d001d4e555e5c32789ff17b9990b000701d001acdf02000a01d0010cff02001a01d001f301010000080401052a071213030101240c0f0914000a04c001eb02000d8329d909861ddafbebf29111e9e3f3f7d7088d9691e4f905f8cbfbfd9d02d9dcdba1d301cfb7d0ade56cd3ffb6bb31b1e8bbd51dd18bbdb309f0aebf9109aff9d1f308dda997c9038ffdf0d102f4b8b2c301dfbbb7f56d8b87b95e000501b801f69aa303001101b80184fdd155e5c327968317c0b50c000701b801ade302000b01b8018301001a01b801ea01000501b801e702000d8529db09861ddfc3eea9c711ecc2a8cc91088eb5b5ae9f05f9c0e2eedb02da91e78fb501cfd7bdefd36ce4d7a28d31b9b3a6e31dd5d1fdd509f1f0d4c709b1b1f59508ded4e2cf0390bba78702f4f1cbc501dfdde0c36d9be7df3ab3b8df1ffb8de566001101b80185928755e5c3279c8517c4830c000701b801aea502000b01b8018501001a01b801e601000504d801b702000d9d29f309861e96a48bc2cf128dafa0c1c9089dace09de70684bab5c0c302df8ef5b4cd01d2d5e085fb6eacf5ade53294b5ac8b1e8ca080ed0a848ad5cf09c2d59cad08eedfe79703969cb48f02fa9ff7dd01e2f9c7eb6ee4eba75e000501d001b5f7fd03001201d001878f55e5c327e49d17efab0b000701d001b4bd02000b01d0019d01001a01d001b6010200000d14181212030206011815030f040514000a01d001af02000da129f709861e9fb490b1bb1292ec89eabd089feba7b0b30686a483a3bf02dff98d909101d395bb89d76ecea5858932a3cb82a71e95ad81b10a878f80bb09c5c5e2f108f1b6fda3039797a0fb02fb92a9e101e3be99876f86abf35e000501d001bfdf8103001201d001affb55e5c327f0a117f6c70b000701d001b5c102000b01d001a101001a01d001ae01020000021109011c0e170202031806180c06011016000707980112ab02000da329f909861ea3fc92e8f11295cabebef708a18acaf9d9068798ea94fd02e0ae98fdf301d3b5a8cbc56edefcf0db32ab95edb51e99f3c1d30a88d195f109c6fe869308f2e2c8a90397d4d7b102fbcbc2e301e3e0c1d56f978c993ab3b8df20c4d2c30ff6e0f76b000d01b80187c4b155e5c327f6a317fa950c000701b801b68302000b01b801a301001a01b801aa01000501b8019902000dad2a8309861ebae49efdff12a3a2c5e59908a7a6fce897068be0ecccb302e2b7d4a2dd01d4d4cc94eb6fb2b48af532d18c84fb1eb0d482fd0a909c80ff09ce97b6bd08f9bcbfc7039a87e7bf02fde9bfed01e58c8cdb6feaedd73acaa18920dd948d0ffcfdb16a000d01b80188aabf55e5c32894ad188c9b0c000601b80103b8cd03000b01b801ad01001a01b8019801020000128302000db92a8f09861ed694adcac312b3d981dff508aee2d29ffb06919dd5f5a702e4f69bb5a901d693dd9fff7096c390e132fecd87cf1ecbfb84c90a99a981c309d6e98a890981c281eb039cf8ae830380c0d5f901e6da80af70cfafbb3afef4a568000501b8018babad03000e01b801a58355e5c328b8b918a1ef0b001401b801b901001901b801128202000501b801ff02000dbb2a9109861edadcb081f912b6b7b6b4af08b081f5e9a1069292bce6e502e5aba7a38b01d6b3cae1ed70a79afcb3338697f2dd1ed0c1c4eb0a9aeb96f909d8a1adab0982edccf1039db5e4b90380f9eefb01e6fca8fd70e08fe13b87d7bf62000501b3018dddd703000d01b30189b9b955e5c328bebb18a5bd0c001201b301210dbb03001a01b301fe0102000011ed02000dc52a9b09861ef1c4bc978712c48fbddad108b69ea7d7df0696dabf9e9b02e7b4e2c7f501d7d2eeab9370fad296cd33ac8e8aa31ee7a286950aa2b6828709dfbaddd506ec83d391039fe8f4c701e8a7f48371b3f19f3bb3c7c11ac5f6f11099d9a908abf5e903e5b5c702a3a091018a9fc755e5c328dcc518b7c30ca0e506929f02e5b101d6b770a933871ed1200dc50a9b09c10983038101e701a5694d372321150f0b070503011311ec010201b600350101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block2 (.nil))
      26 2107 0x501c0019502000c8d28e309861bcde2dcac9f10c8a1d180f90beabccc92fb07c3e0df80b705c2e0c5d5d302c1a09fd5bd01c0e093808b64fbc0e7d52df2a98c9b1bc4cbeddd0996eecf9f08db81b19d4c000601c001f3d5e5df04000701c001a8e6a14aaae19321e4f1fd14a2f7cb0acfa09513000501c001d996e77bc8df6d99a724b38d1edb9b15ebbb12000701c001a7c702000601c001c11ed1220c8d06001a01c001940102000001070081158902000c9128e709861bd6f2e19b8b10cddebaa9ed0beeb197b09707c69fa6938305c4ca93b8cf02c28ab7b18101c19fee83e7659cf0bef92e81bee2b71bcdd8eea10999f2fa8b08ddf1f7e156000601bc01f4d0d2cb04000601bc0194d9e9b54ac3aa8f21f087c114a9d1a70ad2e1b914000501bc01da88f37bf1cb6dbdb324bf911edb9b15f2d712000701bc01a8d302000601bc01d51ed1220c9106001901bc0115880102000014f702000c9728ed09861be4cae8c1ad10d5f9d8a79b0bf4a0889c8107c9fd90eef505c7a8c88d8902c3a9dafaa701c1ffb6c9b165cef881ef2e989fa3e11bdbacaf87099eb9baad08e29ae1c753000601cf01f688f5ed04000601cf01a0a8b2c104000901cf01b3d7f10ad883af07000501cf01dbb4857caeed6df3c524d1971edb9b15fdc112000701cf01aaa502000501cf013cf31ed1220c9707001a01cf01f60102000002014f130c0b42491a0413060c12000b03a7019f28f509861bf6eaf29f8510e0f3aaf9830bfc899ed6b907cefa9f948d05cafbe3d38102c4fe8ab1af01c2feecd0e96691d7b0b72eb6cad0991bedc6b08f09a4c2908508e7fbeecf48000601bc01f7fecfc504000701bc0191d8f903000901bc01c18ba90adf85f707000501bc01dd989d7d80c56ebbdd24e99f1edb9b168bf912000701bc01acbd02000601bc019b1ed1220c9f06001a01bc01df01000503a701d502000ca328f909861bfffaf78df110e6b094a1f70bfffde9f3d507d1b8e6a6d905cce5b1b5fd02c5e8a28cf301c3bec7d4c566b38787db2ec5e0a6b51bf6d3b0d309a7c6baf108eaecb5934c000601eb01f8f9bcb104000601eb01a1c6ac9504000904da01c7e5850ae2c79b07000501eb01de8aa97da9b16edfe924f5a31edb9b16939512000701eb01adc902000601eb01af1ed1220ca306001a01eb01d4010200002a080c0b0118080f01182004010305020116000516010b040102021801180c0c5420030b0d151c011213000b07d401ab298109861c929b80ebc910f1a9e6f3df0c87e780ae8d07d6b5f4cbf105d0b8ccfbf502c7bcd1c3fb01c4bdfddbfd66f5e6b6a32ee48bd2ed1c88edb1db09adcf90c908f0cdc29b48000601bc01faef968904000701bc0198bdf74be384b522b8d3bb14d598bd0a8a959913000501bc01dfeec17dfb896fa881258dab1edb9b16a1cd12000701bc01afe102000601bc01d71ed1220cab06001a01bc01bd0101000014b302000caf298509861c9bab85dab510f6e6d09cd30c8bdbcbcba907d8f4bbdebd05d2a29adef102c8a6e99fbf01c4fdd8dfd96797968dc72ef3a1a9891c91fab29f09b0d3bbb508f3be88df52000601b301fbea82f504000601b30197c9c18b4bfbcdb122c3e8ff14dbf2990a8db7c514000501b301e0e0cd7ea3f56fcc8d2599af1edb9b16a8e912000701b301b001000607cf013deb1ed1220caf07001a01b301b201020000000cbd299309861cbba396deaf1189fbc0ebe907e1cfb4dfc705d8d3eaf9a302cb9abc9fed01c6dcd7acdb688bfcff852fa8ad96eb1cb1e7f48d09bba2d1af08fdc7ffcd49000501b30102ff97ffef05000601b30198f58c9104000901b301f3ac9b0a98efdf07000501b301e3eff77fb2ef70cab725c3bd1edb9b16c28b12000701b301b4d702000601b301b11ed1210cbd06001a01b3018d01000604e401c1299709861cc4b39bcd9b118fb8aa94dd07e48dfbf29305dabdb8dc9f02cc84d3fbb101c79cb2b0b768adacd6a92fb7c2ed871cbaf4f4d109bea6fc9b0980b8c69106ec83d391038092ecdb02a4819bdb0199a68fa54fd1e4d329dbcd8d14fa85f70a9c928b05a7cafd02e4e2837fdbdb70eec325cfc11edb9b16c9a77d000701d501b5e302000601d501c51ed1210cc106001901d50114830101000008030202031701181877010f0303031814051219000701dd0113f502000cc7299d09861cd28ba2f3bd1197d3c8928b07e7ebe6ce8505dd9bedb0d902cda3f7c4d701c7fbfaf68168dfb4999f2fcea3aeb11cc8c8b5b709c2edbcbd0984e1aff708b58dcc950381cb8ffd02e784c48701e7ad89cb5b000901dc0186b89d03000901dc0180fcf103000601dc0198fd71a4d525e1c71edb9b16d4910e000801dc01b501000501dc013ee31ed1220cc707001a01dc01f401020000112a011c190c1c1b020a08050c000000061209180e141a0c270a0a20000a02f7010cc9299f09861cd6d3a5aaf3119ab1fce6c507e98b8a97ab05de90d4a29702cdd983b2b901c89be8b7ef68f08c84f12fd5ee99bf1ccd8ef5d909c4afd1f3098699d39908b6b9979b038288c6b302e7bddd8901e7d1f78557000901b8018bda9303000901b80181e2ff03000601b801adb371b6db25e7c91edb9b16d7df0e000701b801b7fb02000b01b801c901001a01b801ef01000501b8010ccd29a309861cdfe3aa99df119feee68fb907ebc9d1a9f705dffaa2859302cec39b8dfd01c8dbc3bbcb6991bbdc952fe583efdb1cd69bf69d09c7b3fcdf09898a99dd08b990ada7038383b39f02e8b08f8d01e89bd1f97d92e7a73ab3b8df21969dff0ff6e0f708abf5e90583af9b02a3a0910180d69f71dae725f3cd1edb9b16defb0ca0e506929f039fed01d6b770a933871ed1220ccd0a9b09c10983038101e701a5694d372321150f0b070503011313e5010101b500310101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block3 (.nil))
      25 2250 0x100060297011a9be9fdbae50fddbfcba3a30b9e9b91999907939cf3d5ed059f95998be103dfb3db88b302b189d19ccf029fd29d858501b785e3f7c90182dfc7b0eb3c000501db013d81f6d2c305001901d601050f82010a01d101050efd010501cc0101c598ac9901af9aaa9d0197a28bd9018cece8db7d92e7a760a1aaad59d0f1974fd1e4d346cbd2a141ddb9b33ab3b8df32b683f32ef9cdc929dbcd8d3c0035019801350bbf03001a02ef01a9010bd5024ed3bdf8b0af0bbf289509865ff0df81d72bcac2baf91a938ea3af08dbda8be508a2eed1ef07d9f9dcfd02e0fa9ba502c8d39eff01d3e2f6e37d92e7a741ddb9b3208b8e8f11f6c9eb09b1f5f504caddb902c7e5fd75aca56da1ff22c8bf1edb9b14ded969000701d701929d02000601d701bb1ed11c0bbf06001901d7010bd401030000178102000bc9289f09861ab2d289cff30feb97d2c9c50ba7fecda29f0799b9a5c4ab05a3dd9bc39703e2d4ef8bb502b3938cc1b902a1ccc2d3d301b8a587c0ef0183d1a9f7bd60c4969bf13db782c0a52bf0b8d2bf1aa9eee4d908e3a4f6f308aa88829907e0d3d49b02e3adabb302caf19c8901d59b9a857e000501e50196d2b520a783f9128696bd09ba8be304cedbff02ca839b7692b36e818922e6c91edb9b14f0df26000701e50194fb02000601e501ed1ed1270bc906001901e50117800102000019034f0f0101080c0104250d0c13000b08bf01cb28a109861ab79a8c87a90fedf6879dff0ba9f8f2f0ed079ad8c98dd105a4d282b4d503e3a8a6a5cf02b3c898af9b02a1feca96c901b8c4f582dd0183e88ab8e760d4ee87c32bf883bdcd1aaeb5a4fb08e4e78ca908abc0a5bb07e1ff9fa102e3eae1e902cbaab58b01d5c087bf6e000501cf01a28acf20accedb1289a5e709bbdcf904cfc28d02cabca176a6e96e948b22eccb1edb9b14f4ad26000701cf0195c102000501cf0139f71ed1260bcb07001a01cf01f90100050d93010bcf28a509861ac0aa90f6950ff3b2f0c6f30badedbe8e89079d9790a09d05a6bbd097d103e4cf94da8302b4b2b08adf02a2e2d99cb501b984d086b9018495cbbbbb60f69ddee72c879993e91ab7c2a5bf08e7ebb79508aeb0ebff07e4d6b5ad02e4e5ced502cc9ce78f01d689e2b36f000501cd01b8fb8320b7e49f128fc4bb09beffa504d18ea902cbaead76cfd56eba8f22f8cf1edb9b14fbc926000701cd0196cd02000601cd018b1ed1260bcf06001a01cd01e90101000001070081000bd128a709861ac4f293adcb0ff691a59bad0bafe7e3dcd7079eb6b3e9c305a7b0b7898f03e5a2cbf49d02b4e7bbf8c102a394e0dfab01b9a4bdc8a76186f5cab92c8ee3fef71abc88e5e108e9adcccb08afe98fa107e68280b302e5a3858b02ccd6809101d6aecfed73000501cc01c4b39d20bdaf811292d3e509c0d0bb04d1f4b702cbe7b376e48b6ecd9122fed11edb9b14ff9726000701cc01979302000601cc01951ed1250bd106001a01cc01e10101000016d302000bd528ab09861ace82989cb70ffbce8ec4a10bb3dcaef9f307a0f4fafc8f05a99a84ec8b03e6c9baa8d102b5d1d3d48502a3f8efe59701b9e498cc8361a8a5a1dd2c9df9d5931ac595e6a508ecb1f7b708b2d9d5e507e8d996bf02e69df1f702cdc8b29501d6f8aae172000501e001dba3d120c8c4c51298f2b909c3f2e704d3c0d302ccd9bf778cf76ef395238ad51edb9b1586b326000701e001989f02000601e001a91ed1250bd506001a01e001d20102000002040128176a1729071a0f000a06de0116bd02000bdb28b109861adbda9fc2d91083e9acc1cf0bb9cb9fe5dd07a4d2e5d88105abf8b9c0c503e8c3dff79f02b6f0f79dab02a58f86adf901bac3e191cd61daace4d32cb4da96bd1ad2e9a78b08f0f8b7d908b782bfcb07ecdbf7d102e7d6959902cef3fd9b01d7e6f38f7d92e7a742fdcc9f20d9a4eb12a2a0b709c8e6a904d5f2fd02ce84d177ca996fac9b239cdb1edb9b15919d0198000701e70199f102000501e7013ac71ed1250bdb07001a01e701bc01020000320f1d1408181f07040104020c00000004021416040226050a13181701010e24000b039d01e728bd09861af78aae8f9d10949fe8bcab0bc5a981bdb107ac8ebb8fe505b1b5a2e9b903ecb8ab94bb02b9afbeaff701bc82f29ce162bebbeabf2ce29b99911aee90a8d708fa85b89d08bfd4939702eac6dbdd02d1cb93a701d9c483eb0190d788a348c1abf920fae5b713e3a3a10aadf3ff72000501c201d0daf578c4dd709ea723c0e71edb9b15a6f112000701c2019d9502000601c201831ed1230be706001901c20116910101000015e902000bf328c909861b92babcdbe110a4d6a4b7870bd186e3958507b3ca90c7c905b6f28c92ad03f0acf6b1d702bbee85c2c301bdc283a7f563a2caf0ab2d8fdc9be51b89b7aaa3098392b8e108c8a5e6e359000601d501edb7a2a104000601d50191ea91df498b86ed219ca68313f7b0b50ab8b7eb14000501d501d3b19979bfa17190b323e4f31edb9b15bcc512000701d501a0b902000601d501bf1ed1230bf306001a01d501e801020000140102020e0a1701080e2f031701140103011218000a01cd010bfb28d109861ba4dac6b9b910afcff788ef0bd8eff9cfbd07b8c79eece105bac5a7d8a502bdc2b4f9cb01bec1b9afad63e5aa9ef32dae87c89d1b9bd1abab09899b8eb908ce86f3eb49000601cd01efacfbf904000601cd0192cc988749bc98e521b2d18b1484e3ed0abfbab314000501cd01d595b17a90f96bf6f123fcfb1edb9b15cafd12000701cd01a2d102000501cd013be71ed1220bfb07001a01cd01cd010100000f0313120839110830010a10000a01c0010c8728dd09861bc08ad585fd10c086b383cb0be4cddba79107c082f4a4c505c08291819902c080fc8c9701c080cabac164c9b9a4df2ddbc8caf11bb6f8acf70992a88efd08d6d8c7b706ec83d39102f29dc2bd02a4819bdb0193dfa1c34a85f3d921d491d71498f1810ac9fe9f05a7cafd02d7ebd57b8bbd6ce39524a1871edb9b15e0d10ca0e506929f03a5f501d6b770a93ca31ed1220c870a9b09c10983038101e701a5694d372321150f0b070503011315a7010101b600290101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block4 (.nil))
      29 3586 0x6122002140202110601182501050501100008108d011ba3020004000601e70118bca1869f8f0ed7adb6f9890abeb2de8dab12000c01d50103bfbbca84b906000601cf01028cbdacb5ef06000601c9017a84ceafe105000501c40138f9cf9ee905001901bf01050392010a01ba01050392010501b50101b886e6ab05003d01b0012a01001b01b0011ba2010dd30249b4e392ddad0add27b3098606d6a0a4cea704f2b9e7d383029ce08c9a8d01aaeceddcbb59bf8ee7a528d6efbacb18b48fd6ad0891aff28f07dca991ed0798a1ffd702c9b8b0cf02b2e0d59d01c5d583c957000501f101acf7b91df9becd10dddae108e1ecbf04a3d28b02b1fad76dc3cf65fe9d20a1dd1edb9b13adeb26000701f101f7b702000601f101d11cc3200add06001a03a101d1010400000006000601f60118cec18ffce70ee2a789caf10ac69bf4c7e312000c01e40103c289a6eda106000601de01028e85cac1c706000601d8017adfd0b58905000501d30139a48bf6d105001901ce010503a1010a01c9010503a1010501c40101b99088e305000603a1018e81bba301849de1d909003d01b0012d0ae503001a03bd01ef010db90249ebc3aff6b50ae527bb098606db9db2f3bf04f68d8398fb029eb4bbd19501abeca3e3f35a81ee95ed28f59ae78318c6a9d7b50897b8c7e707e28a9ef5079dd0abef02cbae8aa702b4c5b9a501c6e8b9b17d92e7a73ddad8a11e8fe9d510ea988908e8b19704a6eac302b3deef6e95a766caa520b9e51edb9b13bca301810007028d01f9cf020005028d0135f91cc3200ae507001a03bd01b701000503bd010602920118f7c9a5efcd0efaf8e3c2fb0ad7e8c78ba112000c02800103c7f897d98b06000601fa010291c88e9bed06000601f4017cacb5818305000501ef013a83d4bc9b05001901ea01050fdc010a01e501050fdc010501e00101bbc4f6a10500061c8d018feeb1e10185faaf08000506a4015bc69fd5559faa8f4fd1e4d34391b0e93ec1d28b3ab3b8df2ffa90cb2cd3bad120003501b0013401001b01b0011a85010d83024ae6dbf1cee70af727cd098606e6b6f3879504fea8a196a902a292a6ad8701ae8afdb4d15b9884decf29b9bcab8118efa499e708a58c88cd07ef84dca707a9d8cfa502cfd6f48d02b8c89ab701c9b492bb57000501ce01c1d28b1ec28ac71186a28308f78bdd04ae81c102b7e0a56fcd8d67f5b720eff71edb9b13dce126000601ce0102fec503000501ce0136d31cc3200af707001901ce010d8202000515d4010601d301198eb1b284db0f88d0eae99d0ae1cc8394a712000c01c10103cb99abdc8d06000601bb010293c2b3eabb06000601b5017d9e97c7d505006a01b001260b8103001a038a01cd010cf9024bab94968e910b8127d7098606ecd3a4f5d30582f0a3cddf02a49be1d1f101afaaa0fdf75bebbbf8e929dfb2c2c7198684db9108acd6f3db07f69e8cd107b0b2c6c302d28a849b02bae697c101caecb5dd7d92e7a73efaeb8d1ede80b11195eed508ffa1cb04b2808702b9fdc370b39b68d4c1218e811edb9b13eee70181000701da0181a302000601da01851ed1200b8106001a038401e60103000001070081198502000d000601d80119aea9c388d50f9be5dbb8b30aefa48abac906f5ae9df6dd18000601c00103cfe1ae93c306000601ba010296a0e8bef506000601b4017ebdbb90fb05000501af013b838ac3d305006501aa012701001b01aa011984010cc7024c8afcc999ff0b8f27e509860589a1f3e89102a78fb4d29f01b1899fcaf95ce0a2eaa72a94beb0a919a5f29cff08b7a689d50880a883bf07b9e3d3ed02d5b8819502bdf6c6cf01cceeb3f351000501f001caf4c31f858bdf11abd9fb098ad9e504b7cae902bd8ced71c29569d9cf21b88f1edb9b14888926000701f001858d02000601f001cb1ed11f0b8f06001a039a01c2010400000d0803020525062b32030c0205010203101600090cc00118f1020004000601d80119b7b9c7f7c10fa1a2c4e1a70af398d5d7e506f7ece589a918000601c00103d1889cc7f706000601ba01029784f7c4e106000601b4017eeafc93cf05000501af013b98a8efc705006501aa01270b9303001a038001f0010005038001a6acd7e6c30b9327e90986058b8bc1cb8d02a7f9ccade301b1c8faced55d81d2c1cb2aa3d486c519aeff9dc308baaab4c1088398ca8307bcbae9f902d6b2ee8102bee8f8d301cdb88ee74a000501d601e1e4f71f90a1a311b1f8cf098dfc9104b9978502bdfef971eb8169ffd321c4931edb9b148fa526000801d6019901000601d601df1ed11f0b9306001a038001b8010005038001e7020003000601d80119bc81caaef70fa480f9b5e10af592fba6b306f98c88d2cf18000601c00103d1dbd3e29106000601ba010297b6ff87d706000601b4017f81dcd4f905000501af013ba2f885c105006501aa01270b9503001a039401e6010cbd024cb484df8ce50b9527eb0986058c80a8bccb02a8aed89bc501b1e8e890c35d92aaad9d2aab9ef1d319b3c5dde508bbecc9f70884d0eda507bde6b4ff02d6f0a4b702bfa291d501cddcfca17d92e7a73fed9d911f95ec8511b587f9098fcda704b9fd9302beb7ff71ffb76a92d521ca951edb9b1492f37b000701ea0186df02000601ea01e91ed11f0b9506001a039401b3010005039401d3020003000601ec0119c591cf9de30fa9bde2ded50af987c6c3cf06fbcacfe59b18000601d40103d382c296c506000601ce0102989b8e8dc306000601c8017faf9dd7cd05000501c3013bb896b1b505001901be01050cb1010a01b901050cb1010501b40101c08ca8cf0500050cb1013d01aa012b0b9903001a038001d2010cab024ccfb4edd9a90b9927ef0986058de9f69fc702a998eff78901b2a8c3949f5db3da84c12abab4c7ef19bcd2dea908bef0f4e30887c1b3e907c0bdcb8b02d7eb91a302c094c3d901cea6d79550000501d601848dc51fa181c911bba6cd0992efd304bbc9af02bfaa8b72a8a36ab8d921d6991edb9b149a8f26000701d60187eb02000501d60137fd1ed11f0b9907001a038001a90104000018b7020009000601d80119d2e9d6c4850fb1d980dc830afef6b7afb906ffa8bac18d18000601c00103d4fce7e59306000601ba010299b1a4d6a506000601b4017ff3bf9bcb05000501af013bd883f3a305006501aa01270b9f03001a03aa01b6010c9f024cf8bd83cc8f0b9f27f509860590c8aaf48102aab893c0af01b3888bd9e95de5e1c7b72ad195899919caa69f8f08c3b7b585088bea9dcf07c4c0ac9d02d9a3b4c502c1c08edf01cf959fc3500005028001a6b6931fb1e1ef11c4d4cb0997e39504bdfbd902c0d59d72e5c56af1df21e89f1edb9b14a4f926000702800189bd0200060280019b1ed11f0b9f06001a03a4019b01040000450318131d130202010e0a15030d070215000609ce0114014b1007170727010201010c0d000a09be010601d90119e589e0a1dd0fbcd2d3adeb0b86dfcde9f10784a5c8e6a505949bc6b9f903d7cac4cdfb24000601b501029af9c2e1fd06000601af010180cec1a0f306000501a9013c82c0cb8b05006501a4012701001b01a4011891010c8d024daf9da0e5970ba727fd098602ac8cc2f7b701b487c1e1a15ea8c0f5ff2aefc0b5d119dcc0a09708c9c08add0891cbaad707c9eed8b502db998e9d02c3a4f2e701d0a8d5ab4b000501d401d496fb1fc88cf711d191f3099ea7ed04c1949102c2b9b573b79d6bbde72280a71edb9b14b3b126000701d4018bd502000601d401c31ed11e0ba706001901d4010c8802000509b8010601d90119ee99e590c90fc28fbcd6df0b8ad499878d0786e48ff8f1059685949cf503d8f1b382af24000601b501029bddd1e7e906000601af010180fc82a3c706000501a9013c97def6ff05006501a401270bab03001a039d01ff010c87024dcacdafb1db0bab2881098602acf6dad2fb01b4c79ce4fd5ec9f0cda32afed68bed19e5cda0db08ccc4b5c90894bbf19b07ccc5eec102dc93fb8902c497a4eb01d0f2b09f4a000503b201eb87af1fd3a2bb11d7b0c709a1ca9904c2e0ad02c3abc173e0896be3eb228cab1edb9b14bacd26000701f9018ce102000601f901d71ed11e0bab06001a03b201ff0103000017f7020009000602900119f2e1e7c7ff0fc4edf1ab990b8ccebed5db078883b3c2970596f9fb8eb303d9c4ea9cc924000601ec01029c8fd9aadf06000601e601018192e2e4f106000501e0013ca2ae8cf905001901db0106ec83d39105000a01d60102a4819bdb05000501d10101c2e3bedb01af9aaa9d0195b5959b018b909ac17d92e7a75f8ac7d71c003901b9012e0bad03001a03a901f60104170c04020a04050401010202011005040202030d0416054dd8a5b6d7fd0bad2883098602adabe6c0dd01b4e78aa6eb5edac8b8f52b86a0f6fb19ea93e0fd08ce86caff0895f494bd07cdf1b9c702dcd1b1bf02c4d0bded01d1979dd97d92e7a740f6bfc91fd8ed9d11dabff109a39baf04c3c6bb02c3e4c773f4bf6bf6ed2292ad1edb9b14be9b018a000701f0018da702000601f001e11ed11e0bad06001a038e01fb01040000050302260a0e0a600e07191604020a0a02011218000a02f9010601d9011a80b9eeeea10fcd898fa8c70b92bdafc1c5078be19e9e890599d8afe2ed03dbbf8feb9702aecb8a8a83029da5eff3c130000601a9010181d784a8ef06000501a3013cc29bcee7050065019e012701001b019e0117db010bf3024e81adcccae30bb32889098601b5c6d2ecb55f8ccffbeb2b9d81b8a519f7e7a1e308d2cd8ba1089a9cfea307d1f49ad902de89d4e102c5fc88f301d285e6877d92e7a74198e8971fe9cdc311e3edef09a88ef104c5f8e502c58fd974b1e16caff322a4b31edb9b14c9850ca0e506929f038ef901d6b770a938ff1ed11d0bb30a9b09c10983038101e701a5694d372321150f0b07050301130bed010301a200310101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 301 0x11830200050601f50100050601e50100050601d90100051e01c3020b0d16130709080718180b0202050401100502000010b11900056b01ab02220f04250204191602040f0104010e0510a90201060114040b0d1602060b1f1c0904040301120504000010a5021302041404111f1106011f0c050313010101120510a34500051b01a3020d07180b0d1e12170118080103090301100510a102030000109d1c000506019b01000506018f0201000010810700052001fb02060216012011631003060318200504030401121500053f01f30100050601df020100000fdd020e0319081f110917042715010c050fdb020300000fcd023801080601182d030c0a01010711180d0601040114050200000fcb021410180f0904250611080f041b01010110050fc902035100430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block6 (.nil))
      35 286 0x13830200050601f70100051d01ef021b011729131b220d090101010c0512eb1200052501e90100050601b90100053a01b1021f0302160812141606180b1213010e0512af1400051b01af021207180a15121601150415030d080301100512ab02030000129b1c00050601850201000012810700053a01f10218020c241813022c0218020201010e0511ef1400051b01e302042c182a0204210a050407010a0f00064c01e10100053101d90100056401cf02101a180c021c03020134090c0c0f00054a01c502042502051c072101020130190c0511c31200051b01a7026a0a0301073938130302050c05010101100511a502030000119f021506220e01180b061d02180d040205011005020000119902010000119502013c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block7 (.nil))
      36 331 0x15d30271040114060e0a0b0d18160218020c0b100515cf1700051901ab02042d040c280d07040118021006010e0515a9140005190199020d0601170130130c290c060501010e05159702030000158d02130601180b0d0f18092e0608060303011005158b2f00052101fb0100055401e3020403307815011503021107020a020209100514e11600051901d90219112218110403042414040601020e0514d70203000014c1021a180e221102040d0c170102020904010601120502000014b73400050601910201000014870700053901f70246020414130b121107150201180312010201120513f51800053501f3020c0321041414170203122b0407010e0502000013e91700051f01db021f031a3009080303010c092c04040e0513d90203000013d51a00050601c70201000013af020118070c051811040201240f01150e0513ad02031c00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block8 (.nil))
      36 278 0x19d502010000198b020404022a1e1816010111070e04040201100519891d00051901f702070d010102230953130a060402010e0518f30203000018ed1a00050601d90100050601bb02010000189702060e040204170b23021918020b040602100502000018851f00050601fb0100051d01e1021a04070b31010a0c0225010b0c0517dd0203000017af0201000017871e00051f01ff0213020102021303023048020a05080e0516fb1400052101ef0100052101e702091406011a010414150201131d140302100516e51600052101d70201000016c102040d0510080248040e06180c06050101100516bf020300001695026b060601140417010e06040e030718180d050304140502000015ed02014000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1307,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block5 (.nil))
      15 1616 0x1000601f90117c188c4c6dd06000601f3010a89cce6c2f106000c01ed0103adeef7c0fb06000601e7010281f5e1a6fd06000601e101759ea0cbf305000501dc0136daf5ce8b05001901d7010506ea010a01d2010506ea010501cd0101b0e89df105000606ea0187d1b1b17ea5f0e37d92e7a70c003d01b6012e0aa703001a03a401b701000503a401c399cdd4970aa726fd09860e8db8a990eb06b4d3e493a504d9e88ddaf90291c6cc86b701a490e0eaa155fccb8cff278a8aeed117b9a08f9707e8b5afdd07b5b9d9d706f48995b502bcbdf39d02a6d8b1e701bdf1f8ab56a893e53af889fb1ce2dbf71089bcf308b5dced048e8d9102a5f6b5699c9d61fce71effa71edb9b12ccb10181000701ee01e8d502000601ee01c31cc3210aa706001a03a4019b01030000070e1d181817010a0b110a0216010e14000903a8011ea7020004000601d80117c5d0c6fe9306000601d2010a8bc78c91bf06000c01cc0103aec2aedb9506000601c6010282a7e8e9f306000601c00175b5818d9d05000501bb0136e5c4e48505006501b6012701001b01b6011ea6010f9d0246d0f1d4fab90aa926ff09860e9096dde5a506b5f387dccb04dadcf4ccb70291fbd7f49901a4b0ceac8f568da2f8d12791d5d9df17bde6cfb907e9f7c59307b6f1fcf906f5b4e0bb02bcfba9d302a791cae901be96e5e556b8f48b3b83c2951ce8a6d9108ccc9d08b7ae83048ef39f02a6afbb69b0d3628fe91f85a91edb9b12cfff0188000702b401e99b02000602b401cd1cc3210aa906001902b4010f93010400000b0a1b01182f01181404020a0202030103021219000a07df010602b40117d3a8cea4b506000602ae010a91b5fcfda906000c02a80103b0bcd4a9e306000602a2010283bdffb2d5060006029c0175f9a2d19b0500050297013785b2a5f3050019029201050480010a028d01050480010502880101b1f1c0a90500050480010188bad7e97f87f78b7d92e7a756eb94fd50ede3874fd1e4d33fd78fb13ba5eae33ab3b8df2dbe9da32aada7d929dbcd8d1cf986ff1ba5ab951af9f6ad3d003101cd013701001b01cd011df301060704010101020e0d030910020202011a040e0101010101180546f9f9eaed9f0aaf278509860e98b1fbe2d306b9d0f2b8bd04ddbba9a0f102939afbbdbf01a59096f1d956bfaabbc727a8b69b8917cbba909f07eebe85b507bb9ae6df06f9b7c1cd02beb3ccf502a8bd95ef01bf85ae9356eb94fd3ba5eae31cf986ff1095fa9b08bca1c50491a5c902a7dacd69edf562c8ef1f97af1edb9b12dae9019f0007028201eaed02000502820133eb1cc3210aaf0700190282010ef9010300000e03050217140511052809190c01010b16000803e0011bf3020004000601ec0118a0f0f7d2cb06000601e6010ab2d4fcb5d706000c01e00103bbc6fee79d06000601da01028a90ffa4ab06000601d40178fc8ba7e505000501cf0138b9f49b8d05001901ca0106ec83d39105000a01c50102a4819bdb05000501c00101b6b8f2d701af9aaa9d0a003d01b6012b0ad103001a03cd01f2010dfb0248e2d2e6f7e10ad127a709860ec6f6fafead06cee4cf96c304ecfcfeaa8f029aa1c587c101a9addcd1a758daffe1b928a9aeb7f71898e8d4e10888a2f1cb07d3d7bea107909cbdb302c6c7ea8b02b089bf9101c3f7f2ed5987fa833ce8a69d1dd7fe8110cafee508d885bb049eedb702afa4b36cc98b658c911ffdd11edb9b13989701870007029701f493020006029701951cc3210ad106001a03c701f90104000010192e1b020a0b011c0b010901010e000000010803032607180378081021060a0e26000718011a1d0517170213021604010b0d0216011011000c038c010601d80118aec8fef8ed0ecf9298fbdb0ab8c3eda1c112000c01c60103bdc1a4b5eb06000601c001028ba795ed8d06000601ba0179c0acebe305000501b50138d9e1dcfb05006501b0012701001b01b0011bc9010df102498bdafceac70ad727ad098606d2c2b9f2b504efdbb2fec9029bc0e8d0e701aa8da596f1598d87a4af28c08ef9a118a6bc95c7088ce9b1ed07d880a88707949f9ec502c8808dad02b1b58a9701c4e6bb9b7d92e7a73d8aceeb1de8dea710d4ace308dcf8fd04a19fe102b0cfc56d86ad65c597208fd71edb9b13a3810ca0e506929f02f5e501d6b768cb35b31cc3200ad70a9b09c10983038101e701a5694d372321150f0b07050301130de4010301b400130101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1307,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 295 0x11830200050601f50100050601e50100050601d90100051c01c502041704111902190226060e0b04010e0502000010b31700056701ab020318330708071b23060202020e00052d01a90204250704080c16012e02010202050b020102120504000010a5021439022f0116140601090d0101010e0510a32e00051b01a3020b0124050601480b0c0103010d060101100510a102030000109f1c000506019b01000506018f0201000010810700052201fb020813011813052808240507030601070302010101141700054101f30100050601df020100000fdd020c0f0f022102180117010c0c170a0707010112050fdb020300000fcd020205072915026113011c18030606010910050200000fcb02181e01200d0316190c0604040c050fc902034f00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1307,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block11 (.nil))
      35 291 0x13830200050601f70100052101ef021309030d0c240408042c170109040b01100512eb1600052301eb0100050601bb0100053801b3023e180a0c0214110b04050a060c0512af1200051b01af0207142218110516040413010909020401100512ab02030000129b1c00050601850201000012830700053c01f1026b0a03120618220a01020118060e0419100511ef1600051b01e302710601181503180d09021c1301160102100511e11600053301d90100056401cf020305160418180a070714170e07050301101300054601c502040a0f021827024807010a0511c31000051701a90209031d2d031818160209020e0c0511a502030000119f021d020d0506191217020301012c06070807011205020000119902010000119502013a00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1307,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block12 (.nil))
      36 368 0x15d302011604182b0401130c1109100c0515cf1300054301ad020c1a254d0c0c0b0e080515ab020d17021816741122030314020c0515a9020500001599020a1a0c17011404110601180b0c010208070205011405159702030000158d020c04090118171917120303011505080b03011205158b5b00054901fb0100056101e5023b171f01030116100c1008010c0514e3020804190d1b055c120e18041715010e0514e10205000014d90213051a180c0b01301107060b07010e0514d70203000014c30242041a0c0c1804141806060a02030610100502000014b75c00050601930201000014870700054401f90212021408200a0e11063114050c0513f7020a08011d14147b05110321100c0513f50205000013f302041103341517040c0e07010707010e0502000013e93f00051d01db021f18070c10080103011602310c0513d90203000013d51800050601c70201000013b102102a0e180e030716021809020d010e0513ad02031c00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1307,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block13 (.nil))
      36 349 0x19d502010000198b021c020c0c0a3e1a0e030302010c0519891900051b01f7021a04250d28070115031b070601040103100518f30203000018ed1c00050601d90100050601bd020100001897022501030612120617161b02070d030e0502000018851d00054901fd020e180b0d0d0b15010e23011007020e0517130005510117e30224162110010c0a24070304010c0517e1020b0d1404171912032517060801010e0517dd0205000017af0201000017873200052101ff020501111c02010a0e181816070d040201100516fb1600052501ef0201000016e7021c0e060a0b03182e01010a0b0316040808050101140516e52000051a01d90205030201061201a7110828170801190e0516d71500051b01c102090b1e0c0b01181503230c0102120302100516bf02030000169702310d29020524170903020a051695020901021a1818110711070f0902070709100504000015ed02014500450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2354 0xea72af9098613c2cbec9da708efdcd48da906c0eecedf8d02fac9c6d9e301e392c482d576fdc28dcb368ac0fac520b9c0c9c30ae8c098c10aa1fbf68309cb9fa1b503b5fed28103998ab5e701bbdaeca56fc8d4bf3ab8aca11abbc3e50ff88c8962000d01af0191cf8155e5c32b83a712b8a30ca0e50692e102e4a501d6c9180008049401a701001a01b201e101000601b201b72b89098613d8b6c7adb708f9d2fdc39906c89297e4bd02fdf0ff96b301e590cca7857882ccc59b36c6fff0f520dde6aa930af4cce3b10aadb9ced309d5fbf9e503b9e8c4f1039cd3fdf701bdace6d570c5b9cf3af9db9158000501b20189f5f903000d01b20192f1f160e4d72bb3b71ecf9712ccf30ca0e50699d102e4a501d8b91b000801b201b701001a01b201cb0100051286010ec52b97098613ebc3f78bc50982aac1e2ab06cec1a7d9970380e3c0cbb901e6eef3c6ef78f785d5f136fbf6f8bf20fdc7aed90aff97e4f30ab7bfcc9909dfad878f03bd9599b3039fe4ad8501bee4c1df71b2d28d3bb2f49359000501b00199c2cb03000e01b00180b360e4d72bddc51ecf9712def90ca0e5069fd314000501b0018b01000601b001210ec503001a01b001b901000911ef010ecb2b9d0986098686f1a6c506d19ed38b99038282a5e29701e7ce96d4c179a8f9cadf3792cec4f1218b95c2f70b83dcc0fd0abbe6ddb709e3afe8a103beccf4bd03a18ff88b01bfb39fd171e1b8833bcbb5dd53000501af01a09aa503000e01af01bdbd60e4d72befcb1ecf9712e6d70ca0e506a29d02e4a501dae51a000801af01cb01001a01af01b10101000010ad02000ecf2ba109860988c4bbd48106d387c5acc50382ec93f1ab01e88dd8ddcd79ca9c98d337a1dea2bd21949efb8b0b86dfd3d90abed693cb09e686fead03bfc7b19903a282aa8f01bfe7de9d7280d1a73bdbe1b95c000501af01a4d4e103000e01af01e69960e4d72bfbcf1ecf9712ebeb0e000b01af01a101000801af01cf01001a01af01ac01000504a201ab02000ed12ba309860989e3a0eadf06d3fbfebd9b0383a18af8f501e8adb9e29379daedbfcd37a9a691a32198e3d7950b88a19d870ac08deed509e7b2c9b303c084cfc703a2bbc39101c081fdc372909df93be3f7a756000501ac01a6f1ff03000d01ac0194fac760e4d72c81d11ecf9712eeb50f000b01ac01bf01000801ac01d101001a01ac01aa01000605d101d52ba70986098ca0eb989b06d5e4f0dec703848af9888901e8ecfbeb9f79fc908dc137b8b5eeef21a1ed8fa90b8ba4afe30ac2fda4e909ea89dfbf03c0ff8ca303a3adf59501c0b6bc8f72afb79d3bf4a38352000501c701abacbb03000e01c701a3a360e4d72c8dd51ecf9712f3c90e000a01c701dbfb02000801c701d501001a01c701a501010000180427161a010101011819050110010215000809e00110a302000ed72ba90986098dbfd0aef906d6d9a9ef9d0384bff08fd301e98cdcefe57a8ce1b4bb37bffdddd521a6b1ebb30b8ce5f9910ac4b4fff309ebb5aac503c1bcaad103a3e78e9701c0d0dbb572bf83ef3bfcb8f157000501af01adc9d903000d01af0195b7d160e4d72c93d71ecf9712f6930f000a01af01dc9902000801af01d701001a01af01a201000501af019702000ee12bb309860993d9caa0cf06db9fc7c2cb0386c8c3b5c501eaabc286c37adff7f79d37e5e587d321bd89b7e50b94ade7f70acbcbc7a509f28fa1e303c3eec2b703a6858ba101c1d3f7f3738d838952000901af01b8dbef03000d01af01969db760e4d72cb1e11ecf971383850f000a01af01ddaf02000801af01e101001a01af019601020000108902000eed2bbf0986099b92a9a98306e0da9ea6cf0389868de38101ebea88a1e77bc3dfe0f9389394a0b721d8a5e0a10b9db7a08b0ad499e9e109fa94e48703c6ddf8cb03a8dca1ad01c2f1b3d773eacef558000901ac01c68ba303000e01ac0197cb60e4d72cd5ed1ecf971392c10e000a01ac01dee302000801ac01ed01001a01ac018801020000000ef32bc50986099eeed8ed9d06e3b7c9d8d1038aa4f2f9df01ecc9abafb97bf5d3d5e738a9ebece921e5f3f4bf0ba1fbfc950ad8c0faff09fe97c59903c895d3d503aa87ecb301c3c091c97499b4eb55000901a901cce2fd08a8d306000a05c90197d4d560e4d72ce7f31ecf97139a9f0f000a05c901dfbd02000601a901200ef303001901a9011081010100000ffb02000ef92bcb098606e694f58ad3038bc3d890bd01eda8cebd8b7ca7c7cad538c0c3b99b21f3c288dd0ba6c0d89f0adce88c9d0a829aa6ab03c9cdaedf03abb3b7b901c48eefbb74c89ae153000901a901d3bad708a8fc9907000901a9019891df60e4d72cf9f91ecf9713a1fd0ca1a112000701a901e09702000701a9010ef902001a01a901fa01000501a901e702000f8b2bdd098606eeacf7a0d9038fa087d4d701efc6b7e6817dbda3a99f3984ca9eb1229cacc5b70bb48eecbd0ae9ddbff70a8ea2c9e103cdf4bffd03afb698cb01c5fb899175d4ccc34c000901a901e7c1e508b2feeb07000a01a901c8fd60e4d72db08b1ecf9713b9970cb08311000801a901a501000801a9018b01001a01a901e6010200000fe502000f8d2bdf098606efa1b0b1af038fd4fedca101efe698eac77dcdf4d099398c928d9722a0f1a1c10bb5d0b5eb0aeb959b810a8fce94e703ceb1deab03afefb1cd01c695a8b775e4999552000901ce01e9df8308b48dad07000901ce0199ddab60e4d72db68d1ecf9713bbe10cb1d512000701ce01e2c302000601ce011f0f8d03001a01ce01e4010200001b0603271a060114011b180b010705140005140116083401011002040218181d070507011011000a02c8010f9d2bef09860392fcb798f101f1e4a18ef77ed2ff87e939c8d183c722c59782910bc1dd80db0af6d2f3d10a9aaaed9703d29bd19b03b3b8f9dd01c7e7a2e776e0fea5430009019b01fbc8f308bd81bd07000a019b01809b60e4d72de69d1ecf9713d0b10e0012019b011e0f9d03001a019b01d301010000000f9f2bf109860393b1aea0bb01f2848293bd7ee3d0aee339d098f2ad22c9dbde9b0bc39eca890af88acedb06e9acbd8503b3f292df01c881c28d76f0caf73a9cc8ab1abbc3e510fde69108be8fff03e3f7b302a2ae85019b94c960e4d72dec9f1ecf9713d2fb0ca0e5068feb02e4a501d5e36ffd32f31ec51d0f9f0a9709c10983038101e701a5694d372321150f0b07050301130fd1010100000107008101a400370101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block15 (.nil))
      28 2027 0x128f02000db92a8b09861eca92aaf2df12acbe99deb908abbf97aaf7068eea88ca9302e3eab2b8fd01d5bfeb88cb6feacaaf9532ead0acdb1ebffd819d0a95a9d5df09d383e4dd0981c281eb039bd6cc9f0380c0d5f901b0b7b2fb70a3a0b73ae7e6a963000501b5018584d103000d01b50188ef9f55e5c328b8b918a1ef0c001401b501b901001a01b5018e0100060ad401bb2a8d09861eced8c8c68d12af9bc590bb08acddfcc1d5068fdec1dae902e49fa9c0c701d5dfcc8d916ffb9bd68f32f2989bc11ec4c1dda70a96eb9f8d09d4bbbfe70982edccf1039c93eacd0380f9eefb01b0d1d2a170b3fa953af0c68b5e000501e30187b68303000e01e30183cd55e5c328bebb18a5bd0b001401e301bb01001901e301120100050eee01211b040212041412030101170218020e080112000000050c0713160601062702192b040224000c039401c52a9709861ee5b7dce6f312bcee9e8ac508b2f7f6b3ab0694a4dfae9702e6a7fce6b901d6feb1a3ef70ceb298f13397ffc5bf1edb99a9d90a9eb38df309dbd287990989c7c48f039ec682b3038397ec8501b1d4eedf7187baeb3b9ca4f55e000501b50193acfd03000d01b50189e9b355e5c328dcc518b7c30c001401b501c501001a01b501f9010006039701cd2a9f09861ef7d0d3b4ab12c7e3cbd2cd08b7f38b8ea30697f6c3f0ef02e7fbd984e101d7fdb5b6877190f7b4d933b69f80d71eedac9a810aa4b9b3ab09e1b0f3c1098ef5f0a703a0bafbeb0384fcd08d01b2bdebf771caa1e33bbfa3fd5e000501df019cf2c503000e01df01baeb55e5c328f4cd18c5fb0b0014068701cd01001a01e201eb010100000a0105300627011a05130c0a01020e0000000c1210080f170a12011c240c01010e26000a0e97010dd32aa509861f85a3acaeb512cffbcde8d308bbcfbad2bd069ad3efa2f102e99abe9bbf01d8dcd8c3d971c2eba9c733ccf6cd891efafaae9f0aa8fe8fb509e5d884df0992f8d1b903a1f2d6f50386a89b9301b38cc9e971fcaefd3bd9c3a35f000501b801a486db03000d01b8018af7f560e4d72986d309001a01b801d301001a01b801e101000601b801d92aab09861f92f685a8bf12d893cffed908bfabea96d7069db19ad4f302eab9a3b29d01d9bbfbd1ab71f4df9eb533e3ce99bb1f88c8c2bd0aadc2ebbf09e9ff95fd0996fbb2cb03a3aab1ff0387d3e69901b3dba7db72aebc973bf3e2c95e000501b801ab9af103000e01b801b4ff60e4d72998d908001a01b801d901001a01b801d7010005078a010ddf2ab109861fa0c8dea2c912e0abd294df08c38899daf106a08ec686f502ebd888c8fb01da9b9edefd72a6d393a333faa5e5ed1f9696d6db0ab287c7c909eea6a79b099afe93dd03a4e28d890388ffb19f01b4aa85cd72e0c9b15b000901b501b2af8703000d01b5018bf28960e4d729aadf09001801b501220ddf03001a01b501cd01000502e701b102000df12ac3098612f8f3d8d6f108ce9da8a7bf06a8a6c89cfb02efb4b88d9501dcb98887f373bcaef1ed34beaccb831fbf8193b50abfd5dbe709fb9bdaf509a786b79303a9899ea7038d8292b101b6969fa373f6f0ff58000901b201c7ebc903000e01b201a9a760e4d729e0f108001a01b201f101001a01b201b001000508b3010df72ac9098613818bdaecf708d1f9d7ebd906ab83f3cefd02f0d39da3f301dd98ab95c573eea2e6db34d58497b51fcccfa7d30ac49ab7f109ffc2ec9309ab8998a503aac0f9b1038eadddb701b6e4fd9574a8fe9955000901b501ceffdf03000d01b5018de6b160e4d729f2f709001a01b501f701001a01b501a70101000011a102000dfb2acd09861386c6b1d0fb08d4b7a2999506acece5f0a902f1bd8bb38701ddd7ed9ed1748fc5b4cf34e493f5811fd5d8dfe70ac79dcacd0a82b2a2a709ade0aeb103abbbb68d038fa08fbb01b799bbe174cab1d55e000901b601d3e2c303000e01b6018f8d60e4d729fefb08001a01b601fb01001a01b601a00102000001070081000dfd2acf09861389a3dd82fd08d5d687aff306ade19f80ff02f1f282bad101ddf7cea39774a096dbc934ebdbe3e71fda9dbbf10ac8df93fb0a83e9fdb109af8bf9b703abf8d4bb038fd9a8bd01b7b3db8774db8bb35f000901b201d693f503000d01b2018ea3bb60e4d72a84fd09001901b2010dfd02001a01b2019d01000601b201892adb09861399d3e1af8908dd8ee6b8a706b39bf5e58302f4afcce88d01dfb694bebb7583fec5a535998afccb1ff5b9e4ad0ad1e8cc8f0a8cb89fed09b791bbdb03aee88acf0392b0bec901b8d196eb75bfa5e754000901b201e4bca103000d01b2018f9dcf60e4d72aa98909001a01b2018901001901b201118b01010000000e932ae5098613a7a6baa99308e3a8e0a9fd06b7e293b8b102f6b8a08dff01e0d4f9d59975d795888735bef2a6c9208c91b0df0ad9b0baf50a93cee79f09bdebb2f903b19aa2b50394cebbd301b9d4b3a97692e6bd5c000801b50110f0b39b04000e01b50183b560e4d72ac7931ecf970b001501b201210e9303001a01b201fd0101000010ed02000e9f2af1098613b7d6bed59f08eae1bfb2b106bd9cea9cb502f8f5eabbbb01e293bff0bd76bafcf1e335eca1bfad20a7add99b0ae2b9f3890a9c9d89db09c5f0f59d03b489d8c90397a5d1df01baf1ef8d6f8aa1f73a9cc8ab1abbc3e50ff0c2a308a8d3bd03e3f7b302a2ae850190fdc955e5c32aeb9f12afc10ca0e5068feb02e4a501d5e36ffd32f31ec5200e9f0a9709c10983038101e701a5694d372321150f0b070503011310ec010201b500350101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block16 (.nil))
      28 2233 0x13ff02000cc9299b09861ccbb5aeb6cf1193d39bedc907e682f5b1e705dbf189a4c302ccd6a790cd01c7cdb189fb68c781a9e52fc397f08b1cc1f4dced09c0d1c9cf0982d3f8ad08b6b9979b0380f1a88f02e7bddd8901e6f798897ce1e45e00060f8a01fedeef03000801d20104ffe7cb02a2ae857ffb8f71b6db25e7c91ecf9716d7df17000701d3019ee902000b01d301c901001a01d301fe010200000b080302101f070c011805181701180115000811f20113f502000ccd299f09861cd4c1e9ddab11998df2d1cd07e8c0bfdfa305ddd9fbc5ef02cdc0959fe101c88cf3938768e8a3f7d92fd2a7cdd71ccafe958109c3d4dcab0985c3aec108b990ada70381ebe4eb02e8b08f8d01e7c0d68d7ce1e45e00050db80121899ecb04000801b8010581b39704000601b801a3eb71dae725f3cd1ecf9716defb0e000701b5019fed02000901b501220ccd03001a01b501f401000511ef010cd329a509861ce294c2d7b511a1a5f4e7d307ec9cefa3bd05e0b7a6f7f102cedefab6bf01c8ec96a0d9699a97ecc72fe8ff9a891cd8cca99f09c899b8b50989eabfdf08bd938eb90383a3bff502e9dbda9301d983e9a569cfbffd5b000501bc0180c5f303001201bc01e0f555e5c32685d316e9e50b000801bc01b301000b01bc01d301001a01bc01e5010100000107008113e102000cd529a709861ce6dae0aae311a483a099d507edbbd4ba9b05e1abe088c702cf93f1be8901c98bf7a59f69aae993c12ff0c788ef1cdd9185a909c9db81e3098ba29ae908bebed9bf0383e0dea302ea94f39501d9a691f369e099db68000501b80185b9b503001101b80180f5a355e5c3268bd516edb30c000701b801a1f502000b01b801d501001a01b801e001000501b801d302000cdb29ad09861cf4adb9a4ed11ac9ba2afdb07f19883feb505e4898bbac902d0b2d6d4e701c9eb9ab2f169dcdd88af30879ed5a11ceadf99c709ce9fdded098fc9ac8708c2c1bad1038598b9ad02ebc0be9b01da8d8bdd6a92a6f55e000501b8019493fb03001101b80181b2ad55e5c3269ddb16f89d0c000701b801a3bb02000b01b801db01001a01b801d20102000013bb02000ce529b709861d8b8ccdc5d311b9edfba9e507f7b1fdf08b05e8cfa98df702d2bba9fad901cb89ffc9cf6aaff3cb9130ad85ff9f1d81b6e5f909d5e7ccd30996dff3b908c99bb1ef0387cad19302eddebba501dbb8d6e36ae5e7cb64000501c901acd5c503001101c90182989355e5c326bbe5178aa30c000701c901a68502000b01c901e501001a01c901ba01000503810103036c220c0e04230a0a0a000a068b010cf929cb09861db8caf6879f11d593ad9df90883e5f1d3b705f1dbe4b4d302d6ccd0c6bd01cdc7c9f78b6bd6a0d0d530f8d4d39b1daee5fedd09e4f7aa9f09a58d829d08d6cfa0ab038caf80df02f29ab5b901de8fecef6c8ce8f75b000501b801ddd8d903001101b80183e3df55e5c326f7f917aeaf0c000701b801ab9902000b01b801f901001a01b8018d01010000138102000cff29d109861dc69dcf81a911ddabafb3ff0887c2a197d105f4b98fe6d502d7ebb5dd9b01cea6ed84dd6c8894c5c3318fac9fcd1dbcb492fb09e9bc86a909a9b493bb08dad281bd038de6dbe902f3c680bf01def6e6d96cbef69164000501b801ecb39f03001201b801a0e955e5c32789ff17b9990b000701b801acdf02000a01b8010cff02001901b801138002000501b801f902000d8329d509861dcfaa8aa88511e2e68698830889ffebc58d05f6a282888102d8d5a3ecaf01cee6af8de96ca9b793b7319ebbfd991dc5bdcb8f09ecbf998509aca3c9cf08dda997c9038ee198c502f4b8b2c301dfbbb7f56ce0a9cd5e000501b801f69aa303001201b801c9c555e5c327968317c0b50b000701b801ade302000b01b8018301001a01b801f80102000012f502000d8529d709861dd3f0a7fbb311e5c3b1ca85088b9ed0dbeb05f796bb98d702d98a9af3f901cf869092af6cba88bab131a683ebff1dca82a79909ee80e2b309addba4d908ded4e2cf038f9eb6f302f4f1cbc501dfdde0c36cf183ab3a9cc8ab1ffb8de56c001101e30184ddf355e5c3279c8517c4830c000701e301ae01000c069d018501001a01e301f40102000065010f010101181806120513180f0b140201120000000108032c01181701063c010202020e2a000a05f6010d9d29ef09861e8abb8be3db1286a3baa29d089a908eecd306828be8e0df02de85afcef101d2839cc8f76e81d88de93280e29dc71e80baf8910a8093d2db09bef7e9d108eedfe7970394fda39b02fa9ff7dd01e2f9c7eb6eb9b8935b000501b501b5f7fd03001201b501d29b55e5c327e49d17efab0b000701b501b4bd02000b01b5019d01001a01b501c301000601b501a129f309861e93c7c78ab7128bde9186a1089ccdd99a8f0683f4db828b02deef9dde8501d2c2ded2836ea2fadbdd328ff1fb931e89c4b0a50a8396e5b709c1e79fe508f1b6fda30395f7dff702fb92a9e101e3be99876edaebcf5a000501b501bfdf8103001101b50186faf755e5c327f0a117f6c70c000701b501b5c102000b01b501a101001a01b501bb01010000000da329f509861e988de4dde5128ebbbcb8a3089decbeb0ed0684e99492e102dfa494e5cf01d2e2bfd6c96eb3cc82d73297b9e9f91e8e898caf0a84d8aee509c39efaef08f2e2c8a90396b4fea502fbcbc2e301e3e0c1d56eebc5ad3a9cc8ab20c4d2c30ff0c2a36d000e01d0018fa555e5c327f6a317fa950b000601d00103b68303000b01d001a301001a01d001b7010100001f011c300f030618130302060f0101021016000701bd0112a502000dad29ff09861eaeecf8fecb129c8e95b2ad08a486b8a2c30689afb1e68f02e1ace88bc101d481a4eda76f86e2c5b932bda193f71ea4e0d8e10a8ca09dcb09cab5c2a108f9bcbfc70398e7968b02fde9bfed01af99f7976fbf86833ab3a7dd1abbc3e50ff6dca508a8d3bd03e3f7b302a2ae850187f58b55e5c32894ad188c9b0ca0e5068feb02e4a501d5e36ffd32f31ec5210dad0a9709c10983038101e701a5694d372321150f0b070503011312a4010201b600310101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block17 (.nil))
      30 2427 0x16a502000be728b909861aecc481c281108df5cddae70bc0e6a59ca507a99e97d7e905afa799f3cd03eaf7b789b702b8b4dd9da301bbb99eab956297f1b58b2cd0d6bb851ae3cdbd8308f6c4bf8108bcaa89c302e9b8d8c102d1cb93a701d8eee8a70190d788a348a4f88d20edf0e313dbc3d50aa9eccb77000501c201d0daf57895c1709ea723c0e71ecf9715a6f112000701c2019d9502000601c201831ec5230be706001901c20116a40102000015fb02000bf328c509861b87e9b3b695109ea5d286f30bccbfbace8907b0d6f6e09d05b4e1f0d7d103eeeabe9a8302baf2a7cadf01bcf7e4c6b962fbd99ee72cfe85d3e91afee9e5bf08ffcdf79508c4f8abff59000601b901eca88ed504000601b90191ea91df48eeb691218fa49f13efc8f90ab4aca714000501b901d3b199798fd56baed923e4f31ecf9715bcc512000701b901a0b902000601b901bf1ec5230bf306001a01b901fa0100050acd010bfb28cd09861b9a82aa83cd10a99affcefb0bd4a5c8efa107b5d28bbb9505b8b3d59aa902bcc683e98701bdf6e8d8d163be9ebacf2d9ca58f811b90fcd5e70985d49ccd08cad798a749000601bc01ee9d888d04000601bc0192cc9887499fb4e921a5c6c713fcf7910abbac8f14000501bc01d595b179e18d6bf6f123fcfb1ecf9715cafd12000701bc01a2d102000501bc013be71ec5220bfb07001a01bc01df0101000015b902000c8728d909861bb5a7dbf7e110b9cb83fb870bdffedea18507bd8aeac3c905bdeeabfead02bf83ce96c301bfb5aef3f564a286a4ab2dc9d4a7e51bac98fea3098eddd4e108d3a5bae352000601c001f18cbea104000601c00193dfa1c349e8f2ed21c6fa831490fcb50ac5ebeb14000501c001d7ebd57adba16ce39524a1871ecf9715e0d112000701c001a5f502000601c001a31ec5220c8706001a01c001b801000806980115a702000c8d28df09861bc2fab4f1eb10c1e386918d0be5eba8f9f707c0e79a87e305c0cbd7b0af02c0a2b3ada101c094d281c764d3fa99992de0abf4971bb9e792c10993a2b0eb08d7cccc814d000601e301f2c499ab04000701e301a8e6a14a8dd1ef21d7d3e1149aff870acb8bd913000501e301d996e77b98ab6d99a724b38d1ecf9715ebbb12000701e301a7c702000601e301c11ec5220c8d06001a01e301a6010200001c09080612071305172605010103010110000000131307202406151f0e0601010c26000a0db2010c9128e309861bcc86f098c710c79ddcf5910be9deb08ac307c3a4e4b59f05c2b4c9d1db02c18ca1bcb501c0d4948ad364f59ce78d2defbbd1e31bc2f0cad50996a5c3c708dabc829549000601b901f3bed68704000601b90194d9e9b54aa6919b21e2e4f514a1d6930acecbcd14000501b901da88f37bc1876dbdb324bf911ecf9715f2d712000701b901a8d302000601b901d51ec5220c9106001a01b901990100050bf2010c9728e909861bd9d9c992d110cfb5df8b970befcafae3b507c78193f9b905c591f583dd02c2ab86d39301c1b3b798a565a790dbfb2e86939e951bd0bedef3099aea9fd108dee393b349000601bc01f4f6b19104000601bc019fe9cbf504000901bc01abd8e50ad3ebbb07000501bc01dbb4857bfe916df3c524d1971ecf9715fdc112000701bc01aaa502000501bc013c0100050ab9019701001901bc01158702000504b501f102000c9f28f109861bebf2bfe08910daab8cd39f0bf7b18984cd07cbfca8d4b105c8e3d9c6b502c3fee2f1bb01c2b2bbaabd65e9d5f7e32ea4b2d9ad1be2d1cf9b09a0f0c58908e4c1ffdb4c000601c001f6ebaac904000601c001a0d2c98d04000901c001b986fd0adaeba307000501c001dd989d7ccfc96ebbdd24e99f1ecf97168bf912000701c001acbd02000601c0019b1ec5220c9f06001a01c001f001000804b50114e502000ca328f509861bf4fefb86e510dfe5e3b7a30bfba490959907ceb9f381ed05cacccbe7e102c4e8d180cf01c2f1fdb3c9668af8c5d72eb3c2b6f91bebdb87af09a3f3d7e508e7b1b5ef4d000601b901f7e5e7a504000701b9018787d903000901b901bfde890adeab9707000501b901de8aa97cf8a56edfe924f5a31ecf9716939512000701b901adc902000601b901af1ec5220ca306001a01b901e4010006068601ab28fd09861c8797f1d49d10eadb90ffab0c838a9eb6b107d3b587dce505ce9eb0aab902c6bcad9ef701c3f181c5e166cdbde1bf2ed1e1f2911bfdedf7d709a9f9fd9d08ed90a29748000601bc01f9dae0dd04000601bc01a1f084f14fb2cbaf29cba1b114cd8ca10ae5aaff14000501bc01dfeec17dc9dd6fa881258dab1ecf9716a1cd12000701bc01afe102000601bc01d71ec5220cab06001a01bc01cd0101000014c302000caf298109861c90a4acfaf910f095e7e3af0c86fda5c6fd07d5f2d28aa105d087a2cbe502c7a69bae8b01c4b0c3ceed66eee0afb32ee0f1cfdd1c86f7afeb09acfd8ff908efffd8ab06e9acbd8502fad59db902a38ee9d70197c9c18b4bddeca522b6a5cb14d3e3ad0a8db7c505a5c0e102e0e0cd7df2b96fcc8d2599af1ecf9716a8e9018d000701c101b0ed02000501c1013deb1ec5220caf07001a01c101c20102000001070081000cbd298f09861cb08ffcc2bb1183a397c1bd0c94cffec18707deca96a9b305d6b6b2c0bf02ca98dce39101c68eeaeed767e399c0892f95e8d7a71ca6d8b4b109b7c891bb08fa85d5f108aeb3d4f702fe81f1fb02e4e6c6fd01e59addfd67000901d001df9fdb03000901d001fb84e703000501d00180fb70cab725c3bd1ecf9716c28b0e000701d001b4d702000601d001b11ec5230cbd06001a01d0019d01010000101d0e01300a0b03181802080d020e14000702f601149302000cc1299309861cb99cb7e9971188ddeea5c107e187e0d6ef05d89fa4e1eb02cb82caf2a501c6ceacf7e36884bc8dfd2fa4f8b4f31cafe1ecc509bacba49708fcf58c8508b18aeb8302fefcaed702e5d8f98101e5e49c815b000901b701e9dfb703000901b701fcd0b303000501b701a9d770eec325cfc11ecf9716c9a70e000701b701b5e302000501b7013ec51ec5220cc107001a01b7019201020000000cc7299909861cc6ef90e3a11190f5f0bbc707e4e4909b8905dafcd093ed02cca1b0898301c7add085b568b6b082eb2fbbd081a51cbdb080e309bf9080a109819c9da308b58dcc950380b489e102e784c48701e6d2b9877ce1e4933a9cc8ab20f9bf810ff0c2a308a8d3bd04ff81e502a2ae857fe6e171a4d525e1c71ecf9716d4910ca0e5068feb039ea701d5e36ffd32f31ec5220cc70a9709c10983038101e701a5694d372321150f0b07050301131483010101ba00390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block18 (.nil))
      28 3104 0x1f1803010114100c130431080b02030f000b0fb20118eb020004000601d80119bb90fd8eff0fa3bdb1bc990af4e2da98db06f8edade19718000601c00103d1cbc8ddc906000601ba010297adabd1df06000601b4017efdab8df105000501af013ba0f1fdf905006501aa01270b9903001a02fd01ea010cbd024cb1b2f7acfd0b9927eb0986058be9e5e9b302a8a4b9f5dd01b1e2d5f9eb5d8f8ec5f52aa9e3d9fb19b2d5b5fd08bbc791ff0884ada9bd07c0bdcb8b02d6e4b8bf02c094c3d901cdd5eed950000501d301848dc51f94e29d11bba6cd0992efd304b9e9bb02bfaa8b71fbbf6ab8d921d6991ecf97149a8f26000701d30187eb02000501d30137fd1ec51f0b9907001a02fd01b5010400000006000601d80119c8e3d689890fabd5b3d29f0afacfa4f1cd06fcc9dda5b118000601c00103d3c58ca5ef06000601ba010298c387b0a906000601b4017fc1b1f38705000501af013bc0d382bf05006501aa01270b9f03001a038301cd010cab024cdaab829b9b0b9f27f10986058ec7919bb502a9c39f8cbb01b2c1f987bd5dc182bae32ac0bba6ad19c0a3ca9b08c08bee890888d4badb07c4c0ac9d02d89c93c902c1c08edf01cec48bdf50000501d901a6b6931fa5bbfb11c4d4cb0997e39504bc9aed02c0d59d72b8c96af1df21e89f1ecf9714a4f926000701d90189bd02000601d9019b1ec51f0b9f06001a02fd01a601000502fd010601de0119dafcccd6c10fb6cae19aa70b82b5b392e50781c4f280a9059298f5de8d03d691e6b0f724000601ba01029a8ad783e106000601b40101809c90a4cf06000501ae013beaff88c705001901a9010502fd014c01a401280ba703001a02fd01a7010c97024d90f5e683c30ba727f9098602ab96fbaae301b3c0fd99d55e83c7d6cb2adedae1c519d2b6bac308c69293c1088eb3a78307c9eed8b502da918d8102c3a4f2e701cfd787e74a000501d901d496fb1fbbdea311d191f3099ea7ed04bfb28502c2b9b5738a816bbde72280a71ecf9714b3b126000701d9018bd502000601d901c31ec51e0ba706001a02fd0193010300000006000601de0119e48987fd9d0fbc85b7feab0b86a8baa3b1078482bcade5059481e7ffb903d7b893b6bb24000601ba01029aeebeedbd06000601b4010180c9bfbdb306000501ae013c80958bcb05001901a901050380014c01a401280bab03001a03a10195010c8d024dac9b97f7d70bab27fd098602ac80e9b9f701b480bfa2e15ea4eaa4bf2aedeabf9119dbbff2d708c995a69d0891a2dd9707ccc5eec102db8bc9dd02c497a4eb01d0a0c5eb4a000503a101eb87af1fc6efb711d7b0c709a1ca9904c0fdd102c3abc173b2dd6be3eb228cab1ecf9714bacd26000701fd018ce102000601fd01d71ec51e0bab06001a03a1018a01030000188d020009000601ff0119e8cfa5d0cb0fbee2e3b0ad0b88a1fdebd70785a1a1c4c30594f6a1908f03d88ba9f99d24000601db01029ba0b2e2ab06000601d5010180e09789e506000501cf013c8ae08d8d05001901ca010503b8010a01c5010509a8010501c00101c2e3bedb05000609a80194fad197018b909ac17ce1e4935ee5a88358c4bfb515003901a4012f01001b01a401188c010c87024db9edf0f1e10bad27ff098602acb5e0c1c101b4a0a0a7a75eb5bbcbb92af5b2adf719e084cee108cad6efcb0892dab8a107cdf1b9c702dbc8e88b02c4d0bded01d0c5a4ed7ce1e49340f6bfc91fccb88111dabff109a39baf04c1e3b702c3e4c773c78b6bf6ed2292ad1ecf9714be9b76000701f3018da702000601f301e11ec51e0bad06001901f3010c8601040000171b050c070e0a1602160115040612011017000a08b4010601de0119f6a1fecad50fc6fae5c6b30b8e8ec8c4c90788fdd188dd0597d3ccc29103da84edc1c324000601ba01029cb68ec0f506000601b4010181a49deefb06000501ae013caac191d305001901a9010505f0014c01a401280bb303001a02fb01f1010bfb024de2e5fbdfff0bb32885098602add4c5d89f01b4ffc3b4f95ee7afc0a72b8c89faa919edd2e2ff08cf9bcbd5089781c9bf07d1f49ad902dd80c39502c5fc88f301d1b3c1f34a000501d70198e8971fdd91df11e3edef09a88ef104c494e902c58fd97484956caff322a4b31ecf9714c98526000701d7018ef902000501d70138ff1ec51e0bb307001a02ef01f80103000017bf020009000601d9011a91c7b0bee90fd7aae9f2bf0b99e7ddf6ad0790b6b09191059d8ea3a69503ddf7f4d28f02b0929085db029ee1c5fe8901b6be89d09d0182acabb9a73c0005019d013cea839adf050065019801270bbf03001a03b601be010be7024eb4d691bcbb0bbf289109865fcb97aa832bb9b9938d1a88ef8bbb08d8a583e9089fcfebfb07d9f9dcfd02dfeff9a902c8d39eff01d38ffbff7ce1e49341ddb9b31ffec59b11f6c9eb09b1f5f504c8f7cd02c7e5fd74fea96da1ff22c8bf1ecf9714ded9690007029e01929d020006029e01bb1ec51c0bbf060019029e010bdf0104000001070081000bc9289b09861aa8a6c4dfcf0fe4fdc2ecc90ba3c7afdfeb0796d0aa82e705a1d4c0f9c303e197e59ff902b29ae3abcd02a0db89c6af01b7dceee6fb01839de1b7a1609eadece53d9efaa2a92bdfa0bd8b1a9fc6d7ed08dfecf2cf08a6e6b3ad07e0d3d49b06e9acbd8502e2a2918f02caf19c8902a38ee9d701d4c7d78901c6c3f79f01aed5d9810197ea87ab018de7b0cd7ce1e49360cf90a75a9ef0b14fb2cbaf46ed9d834296d2b53a9cc8ab32ce82b92fa2baef29cba1b1209ab08d1eaee7ef1e8aa5bb128696bd09ba8be304ccf4cb02ca839b75e48f6e818922e6c91ecf9714f0df01f0000701fe0194fb02000601fe01ed1ec5370bc906001a01fe019501010000061406083406150102181e0701050501100000003c02071622070c111a1d14050c26000b06d601cb289d09861aacece2b2fd0fe7daee9ecb0ba5c0f3a8910797ef8f99c505a2c8fa8a9903e1eafbe2db02b2cfdab39702a18cfdbb9d01b7fccfebc10183b4b983d360aeff93df3da9c5a3eb2be6e8abf11aa48bb3f708e1aebbfd08a89e8eb707e1ff9fa102e2dfafbd02cbaab58b01d4ecb68b73000501cf01a28acf209ff8d71289a5e709bbdcf904cddab102cabca175f8bd6e948b22eccb1ecf9714f4ad26000701cf0195c102000501cf0139f71ec5270bcb07001901cf01178d02000601cf01cf28a109861ab5f99dd9d90fed95c582cf0ba9b3fab8dd079aacd9c78105a4b1ecabc503e391a8e89f02b3b9c8c2ab02a1f0e5a4f901b8bc91f4cd0183e1e89cb760d0a1e1d32bf5f889bd1aad94ec8b08e4b1ced908ab8dc4cb07e4d6b5ad02e3d9ec9902cc9ce78f01d5b5f48f6e000501cf01b8fb8320ab89eb128fc4bb09beffa504cfa5fd02cbaead76a1996eba8f22f8cf1ecf9714fbc926000701cf0196cd02000601cf018b1ec5260bcf06001a01cf01fd01000504fc010bd128a309861ababfbbad870feff2f0b4d10babadbe8183079bcbbedddf05a5a6a5bc9b03e3e4bfab8102b3eebfc9f502a2a2d999e701b8dbf2f9930183f8bfe8e960e0f388cd2bfdbff8a31ab1d9c89508e5f3988708acc59fd507e68280b302e4978ac702ccd6809101d5dad3916f000501cc01c4b39d20b0d2b51292d3e509c0d0bb04d08be302cbe7b376b5c76ecd9122fed11ecf9714ff9726000701cc01979302000601cc01951ec5260bd106001a01cc01f50101000016e702000bd528a709861ac3cbf6d3e30ff5adc798d50bafa0c591cf079e89898b9b05a78f97ddc703e58aecb0c502b4d8add98902a386c183c301b99bb5829f618295d6c12c8ccfd5ef1abae380a908e8f6aae308afb4d5e907e8d996bf02e591c7a302cdc8b29501d6a4919572000501e101dba3d120bbe3c91298f2b909c3f2e704d1d7af02ccd9bf76dea36ef395238ad51ecf971586b326000701e101989f02000601e101a91ec5250bd506001a01e101e6010200001a100c1d0105015a02060a0401020e14000a01d0010bdb28ad09861ad19ecfcded0ffdc5c9aedb0bb58d8feac107a1e5b8cfb505a9ecc38fc903e784aff8eb02b5f792efe702a49c9ce28d01b9fad88ff161b489cbaf2ca3a7a2a11ac8b194c708edbb86ed08b3dbe78707ecdbf7d102e6c9a2ad02cef3fd9b01d792ae9b7ce1e49342fdcc9f20ccbda712a2a0b709c8e6a904d488e102ce84d1779bad6fac9b239cdb1ecf9715919d0ca0e5068feb0399f101d5e36ffd3ac71ec5250bdb0a9709c10983038101e701a5694d372321150f0b070503011316cf010101c6002f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block19 (.nil))
      18 2503 0x18100b32100813030f010404020d0005079e01010101011602090703020201185d451509011213000a07a0010601dd0118a583aad09106000601d7010ab4b8a4c6f506000c01d10103bc92e1c2a706000601cb01028abebac1b106000601c5017990e0b4ff05000501c00138c3c6cbf705001901bb0105038e014c01b601280ad703001a03c701e7010df70248ef89fff0b30ad727a909860ec9b599c9d706cff5a2f2f904ede788c39d029ad1e0fbd301a9cad3e3e558ea93c0bb28b0a091d5189cf9d7b30889d39d9107d4feebf307949f9ec502c6ffced102b1b58a9701c499af975c000503d0018aceeb1ddd879310d4ace308dcf8fd049fca9502b0cfc56cdbd165c597208fd71ecf9713a381260007029101f5e5020006029101b31cc3210ad706001a03d001050ee5010001000602a50118b2d683ca9b0ed1cd9bdfdd0abaa4ef9fe712000c02930103be8ca58acd060006028d01028bd4969ffb06000602870179d4e79a9505000502820138e3a7d0bd05001901fd01050492010a01f801050492010501f30101b886e6ab0500060492018ce0eda70183bbdbb17ce1e49359c9a2d353d4c5e54fb2cbaf41d7eedf3dacf7b93a9cc8ab2ef5cf8d2be99ebb29cba1b131003501bf01350add03001a04b201bf0105030127060a020b03100c010309070110054998828aded10add27af098606d3d1d2b79304f0c4b3f59f029bf0c692b101aaa9f6f1b7599c87b5a928c6f7de8718aac7ebd1088e97f99b07d9a5fd910798a1ffd702c8b7a9db02b2e0d59d01c587cc9d65000504b601acf7b91dede0f110dddae108e1ecbf04a1fbc702b1fad76d98db65fe9d20a1dd1ecf9713adeb26000702f301f7b702000602f301d11cc3200add06001a04b601df0103000016040e0a2d0214130a1a0803010b0e0000000f180819010922050c0b0f0a18010e2600071801011307380a050118180705020601020210000b04b6010602c90118c4eefa97d30edcc2c9a7e50ac28afdc0ff12000c02b70103c0d8ff95d506000602b101028d9be5f3b306000602ab017aafc5cbdd05000502a601398dd3d6c505001902a101050dfe010a029c01051187010502970101b99088e301aed5d981018dc9eabf01849de1d97ce1e4935a8c89cb5492f8ad4fb2cbaf4288edb73ddad8a13a9cc8ab2f98ce952c89f5f329cba1b11e8483991ca8aef31c86a88f1abbc3e51ab993c518f9fab71282b58f10ea98890ff0c2a30cefb89d64002d01c3013d01001b01c3011b8b01040403100905021a010202010a04020911050101140549cecceec6f90ae527b7098606d8cce7928b04f49698b7f7029dc4a2b0d901aba8fb83cf59deccd19128e597999f18bcdadbf908949e9ed307df84e9b9079dd0abef02caaca39302b4c5b9a501c69ac8a57ce1e4933ddad8a11e84839910ea988908e8b19704a592df02b3deef6dea9366caa520b9e51ecf9713bca301950007029501f9cf02000502950135f91cc3200ae507001a03c501c501030000061b152724150f01010206030c0000000403020c0a1a160354112b2403040204250008180108080535060c0501181302031a0c0a011011000a039a010601d80118ede78585f10ef58acfe9f70ad3d0ddcbd512000c01c60103c6c5c9eec706000601c0010290dcf98f9106000601ba017bfbd9fb9f05000501b50139ecf6e49705006501b0012701001b01b0011a9f010d9d024ac9b58f91d30af727c9098606e3e1f5ded904fcae9acdfd02a1a0d1f4f301adc6e4acc55af4a8afdb29a99dfeb518e5c598d308a1ecb2f107ebfa9d9307a9d8cfa502ced3b4b102b8c89ab701c8e59fb757000501ea01c1d28b1eb690b31186a28308f78bdd04aca6f502b7e0a56fa1b167f5b720eff71ecf9713dce126000601ea0102fec503000501ea0136d31cc3200af707001901ea010d8f01030000010b01012f020190180501101b0c14000a0cc5010601d8011984c699a6d70f82dda8e4810addb0afb59312000c01c60103c9e5babcb106000601c0010292d6bcd7b706000601ba017ced8ff99905000501b5013aa1edebe105006501b001270b8103001a039a01e7010cf9024b8dd2cbf4850b8127d3098606e9fbefd0af0580f4b8a1ab02a3a9a59ae501aee5c9c3a35bc7bef2bd29cf85a8b318fc9ce58508a9b4a1d707f390e4c507b0b2c6c302d185cc9702bae697c101ca9cfac17ce1e4933efaeb8d1ed1fba51195eed508ffa1cb04b0a3f302b9fdc370879768d4c1218e811ecf9713eee70181000701ea0181a302000601ea01851ec5200b8106001a039401f301030000222d051602060f021d210710000a0394019d020003000601d80119a4b1e8ee990f95ead8c28f0aeb8388af9d06f2d3b3efc118000601c00103ceabd88fdf06000601ba010295b3e889b906000601b4017e8bf58ff705000501af013aebfaf6af05006501aa01270b8f03001a0399019c010cd3024bed95bacacb0b8f27e109860587a3c8968502a69be6cfeb01b0c3f0e38d5cbbf883932a83fcaffd199bfde9cb08b3ffa39907fd96e28b07b9e3d3ed02d4b2a0d902bdf6c6cf01cc9e93cf50000501ef01caf4c31ef8f7ab11abd9fb098ad9e504b5ecbd02bd8ced7195d969d9cf21b88f1ecf9714888926000701ef01858d02000601ef01cb1ec51f0b8f06001a039901ce0104000020240e1a060d05161d0908050c1200070698011989020004000601dd0119adbea494f50f9ba5afa6930aeef68fbfe906f590fe9cfd18000601c50103cfd28595a306000601bf01029697cff39506000601b9017eb9a4a8db05000501b4013b8190f9b305001901af01050389014c01aa012801001b01aa011988010cc7024c88baecbedf0b9327e5098605898cbab7b102a785d4deff01b183b2ec995cdd9ad1872a938c8dc919a587a1df08b782b5f5088086989f07bcbae9f902d5acddb502bee8f8d301cce7d1d351000501e401e1e4f71f8488bf11b1f8cf098dfc9104b7b88902bdfef971beb569ffd321c4931ecf97148fa526000801e4019901000601e401df1ec51f0b9306001a038e01c4010400000107008118ff02000d000601e20119b284c1e8a30f9e82dad8950af0efd3888f06f6afe3b3db18000601ca0103d0a59bd88506000601c4010296c9c3e88306000601be017ecffbf58d05000501b9013b8bdbfaf505001901b40106e9acbd8505000a01af0102a38ee9d705004201aa012901001b01aa0118fe010cc1024c968dc5b8e90b9527e70986058a80f3c88702a7bacbe6c901b1a393f0df5cedebf8812a9ad3fcaf19a9cbfde908b8c3ffa30881bdf3a907bde6b4ff02d5e9fbe302bfa291d501cd8cb0d57ce1e4933fed9d911f89d18911b587f9098fcda704b89def02beb7ff71d2e36a92d521ca951ecf971492f30ca0e5068feb0386df01d5e36ffd37e91ec51f0b950a9709c10983038101e701a5694d372321150f0b07050301130cbf010401ae001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,2,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0x11810200050601ef0100050601e30100050601cf0100050601bd0100051d01b502100106420713032e080f05010c0510b31200052b01af0100050601ad0100050601a70100051f01a502470b230201260a181408010e05010e0510a30203000010991a000506018b0201000010850700050601fd0100050601e90100050601e70100051c01d50204140f1914090f1b0918080508040e050200000fd3020100000fbd021604101c042d030b0904180301150e050fbb02033200430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block21 (.nil))
      35 214 0x13850200050601fb0100050601f70100051c01c70210011e103101060d102103050301100005690112bf0200050601bb0100052101a9021408130e1d0a1601011817010c010507100512a502030000129102010000128f2200052001fd0211092f2806010101181304010c0104040202121500051c01ef0100051c01e5020604180610022a030318180d06060e0502000011db1700050601d10100050601b30100050601a90100050601a30201000011a1021805020401183f020710080f070e05081005119f02030000118f02012400450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block22 (.nil))
      36 283 0x15bd0201000015ab0222090e2d0102142c0401020101010e0515a902030000159f02050904300414180b0b0218020a010b011005020000158b3900050601f50100051d01e902112a0b0a04211b090f0e0a010c0514e71200052501d30100050601c70100053a01a1021812172b1c2002060402030601010e05149f1400051b019702180a1701171602011305180d02020701100514930203000014870201000014832200053201f90218022d022a06191107070a0104030e0513f7020202023f0a601502161e0f0501010e0513f50205000013e92d00051e01e50201033102018a310401120402010c0513e30203000013d51900050601bf0201000013910210233910041c14040204040704040e05138f02031c00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block23 (.nil))
      36 279 0x19a30213040219065404012604010202030e05199d1500051d018f020e070a26021801111c03180c01040104010212051989020300001985021606110f0f011712070e220c09010201100519833300051901f1020905070d1d1815020116021a16010e0518ed0203000018d31a00050601ad01000506019b0201000018910700052101f7020d0605020e0a41050105270318010101100517f51600052101c302010000179b021a04050a260129061405170d06040201100517990203000017930203030409121a165423161b1205020e0502000017833800050601fb0100050601eb0201000016d5021008090d2c0617013507020307010e0516d10203000016a92000050601ff0201000015e502010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block20 (.nil))
      11 1561 0x3804020a18180b0805090f1701181702100000001400060dbe010503b2010601d301179cc8b18bad06000601cd0109f9fab9ce8106000c01c70103a8d3bdefab06000701c101fee5a58fcd05000601bb0173e89cc1a305000501b6013685fc9ebb05006001b1012601001b01b1011fc9010feb0245d5d993a2870a9b26ed09860df7c583ed9b06aad9c7c8f504d2c1d6cf89028e9ded98a701a291f4dbb154f78cafef26cdb495e11794ec8d8707dca484ad07a9f7bfc702b8d2bfed02a4819bdb01bbcb8cdb7ce1e4933ec3d9c91cb685e71186e9f108abf5e90487dca102a3a09167f8ed618adb1edb9b1ecf9712b6dd01830007028601e5b1020006028601871cc3200a9b06001a03b701e4010300002606041302031815031304010e0919020b01020202020201180000001202011703170c0e130410051c03090309011234000a03af010601d30117b7ede2ffc106000601cd010a85d3ceffe506000c01c70103acc6c4fff706000601c101028190dccce106000601bb0174f0aa8bcf05000501b60136c5bea7c705006001b101260aa703001a03b101db01000503b101a7c9a8fec30aa726f909860e87f58899a706b292a6d1a904d7fcadb38d0290dbb7c5e301a3d0baf6d555daf499cb26fae3aec517b088b5c307e5adbcc107b2c5e28302bbc1f68102a6d8b1e701bda7c6e75100050280018d97cd1cd7b9a3119aef9508b5dced048cbf8502a5f6b568f38161fce71effa71ecf9712ccb1260007028001e8d5020006028001c31cc3200aa706001a03b101ad0103000068060505090f1818180b0b1a02030113101600061d011402150513053016040305080402011010000c0a95010601d30117bcb480d2ef06000601cd010a87cd92c88b06000c01c70103ad99dbc2d906000601c1010281c2d0c1cf06000601bb01758781d88105000501b60136d089a98905006001b101260aa903001a03c001c9010fb50246b59c81f8cd0aa926fb09860e8ad2b3cba906b3b18be88704d8f0e6c3e3029190aecdad01a3f09bfb9b55ebc5c0c52782ab9dab17b4cd91cd07e6ef85ef07b3fdbd8d02bbff94af02a791cae901bdcca5e957000503cf0199b7a31cdd81ed119e9adb08b7ae83048da4eb02a6afbb6987af628fe91f85a91ecf9712cfff260007028f01e99b020006028f01cd1cc3200aa906001a03cf01a401030000061d100c1801181408140d0c0c12000706fe011e970200040006028c0117ca86d9ccf90600060286010a8db9dda0fd06000c02800103af939f8aff06000601fa010282d8aca09906000601f40175cb88bd9705000501ef0136efeaadcf05001401ea0106f9b7c1cd05000503bf010a01e0010503bf010501db0101b1f1c0a905000603bf0188859dbd7f87f78b7ce1e49356c992e150ede38714003901c0012f01001b01c0011e960122070108120b010f0a07100f030c0201100546de948ce6eb0aaf278109860e92eab5e1af06b78dbbaca104dbce91f5e50292af93e48b01a4cfbf88ed569db9b5b3279982e9dd17c29ba5eb07ebb3e1f907b8a4ceab02bdb6efb902a8bd95ef01bebac2ef7ce1e4933fbe96a51ceddbcb11a89dad08bca1c5048fd69d02a7dacd69c4b962c8ef1f97af1ecf9712dae901920007028801eaed02000502880133eb1cc3200aaf0700190288010f8b01040000010700811c9102000e00060286011897b0d1d6870600060280010aaecbd9ee8306000c01fa0103ba999dfa8106000601f4010289a8dee2e706000601ee0178ccd9cfe905000501e90138a3e5c7b105001901e40106e9acbd8505000a01df0102a38ee9d705000501da0101b6b8f2d701aed5d981018bc3b1c30182a8d1f57ce1e49358e5889f52f6f9f94fb2cbaf418eb0db28003901b6013101001b01b6011c90010e890248c691f582950ad127a309860ec19d97b3d106cc98f3aedf04eb89dd919b0299b2fbe4f501a8ebb0d69358b89fcbcd2899c8c5a3188fabc39508858ec18707d0d7dad507909cbdb302c5c7f3c702b089bf9101c3ab929158e5889f3ce8a69d1dccadb510cafee508d885bb049d98e302afa4b36c9ec7658c911ffdd11ecf971398970ca0e5068feb02f49301d5e368cb35951cc3210ad10a9709c10983038101e701a5694d372321150f0b07050301130e88010401ba00130101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1303,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0x11810200050601ef0100050601e50100050601cf0100050601bd0100052301b502130105120d18260801012f05080405020101120510b31800052701af0100050601ad0100053a01a9020c010612151b14010318130504110202100510a71600051901a5020f23021503072602240d090a05010e0510a30203000010991a000506018b0201000010850700050601fd0100050601e90100050601e70100051e01d502050718141107120305010118210a010510050200000fd3020100000fbd020f0c0910110601040c1f011814040304110112050fbb02033800430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1303,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block26 (.nil))
      35 239 0x13850200050601fd0100053b01f9021a18130306140d08020130040c050301100512f71600054301c702342c181701080c01030414180202050606041400054f0112bf0200050601bb0100052301a90211140e03070a0e140414041e030601050301120512a502030000129302010000128f2400052001fd0202050304180a0a04302b0509020501040301121500051e01ef0100051e01e5021102031109113003041712100a030201100502000011db1900050601d10100050601b30100050601ab0100050601a50201000011a102160d0d291a051a04090207010c05119f02030000118f02012000450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1303,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block27 (.nil))
      36 307 0x15bd0201000015ab0201181323110402013a02050304010e0515a902030000159f020b04091817010d071f01050906010e05020000158d02090c310103300b030604181008010e05158b4a00052101f50100052101e90213041a1f150b0207171b100201010102100514e71600052501d30100050601c70100053c01a1020b0904180d061d18042b031303010e05149f1400051d01970271011e0e02080d0b040d06011818090e0101120514930203000014870201000014832400053401f90215080d2208040c041701182c04010e0513f7020702020119140b0f02600a020a3b0f01100513f50205000013e92f00051f01e50211020127071e11180714041502020e0513e30203000013d71a00050601bf02010000139102120f090a1030181b010f04020c05138f02031a00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1303,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block28 (.nil))
      36 305 0x19a3020608152c1223110b070706030c05199d1300051b018f021e020f091829060b0e17030403070207100519890203000019850271070a23011433030414100701010e0519832f00051b01f102120402160109280d150e1803070d0101100518ed0203000018d51c00050601af01000506019b020100001893020c060c0610014a16031c060602040201100518911c00051b01f9020b020809081815140532020e01050201100517f51600051b01c5020a02260a0e181601050c071912030301100517c316000515019b022e07020c0c1a0f0303020a05179902030000179302050812087002070905020a0502000017832800050601fb0100050601ed0201000016d5020917120e0a0806581f3a09070c0516d10203000016a91e00050601ff0201000015e502010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block25 (.cons rankEight1155Head1217component_11Block24 (.nil)))
      22 1114 0xa9b26ed098601ebe598b8f2a14eccb2e8a68b4acbefb7fbe118eecfe7fecb179cc8b18bad0ef5c9beb2ad2c000601ce0104fcc394e68f02a1aa958bc101adccbfeda754f78cafef29aacc93f71794ec8d8708a28f9dcb07dca484ad02b8d2bfed30000601ce01bbcb8cdb7d92e7a73ec3d9c91cb685e71186e9f108f7b1af0487dca102b7eac767f8ed67d0911edb9b1ecf9712b6dd2f000701ce01e5b102000601ce01871cc3250a9b06001901ce011fd3010100001ee502000aa726f9098601edfaa5d8ed854fa8e1f2f9d74ba3c498ecc5198bec88a49717b7ede2ffc10f878dd1e2c135000701ce0182af9ba0eb02a3fe9883a501af98c1cee355daf499cb29db95dbf317b088b5c308abeadf9707e5adbcc102bbc1f6812f000701ce01a7c6e77ea5f0e33f8d97cd1cd7b9a3119aef9513000501ce018cbf8502b6f0b368f38167d0911effa71ecf9712ccb116000701ce01e8d502000601ce01c31cc3250aa706001a01ce01e401000501ce01d302000aa926fb098601eea8bd9e96eb4fb894b4dcf94bb292a8ffab1990dbb8aab917bcb480d2ef0f8a83d4ffef2e000701ce0183abf1d5a502a4b6edeccb01afbac1f4ad55ebc5c0c529e3a1fd9d17b4cd91cd08adb9ffb907e6ef85ef02bbff94af2f000601ce01bdcca5e97ebeb2ad3f99b7a31cdd81ed119e9adb14000501ce018da4eb03000501ce0187af67d0911f85a91ecf9712cfff0e000701ce01e99b02000601ce01cd1cc3250aa906001a01ce01d2010200001e9f02000aaf2781098601efb383ee949d4fe6abfa86df4bddfcd9b7dd199fa9c8bd9f17ca86d9ccf90f92e5ded7f934000701d40186a1f4f2d302a5e0efa8bd01b0a0c2e58b569db9b5b329fbc6e19b17c29ba5eb08b2a7e09f07ebb3e1f902bdb6efb92f000601d401bebac2ef7f87f78b3fbe96a51ceddbcb11a89dad14000501d5018fd69d02b6f0b369c4b967d0911f97af1ecf9712dae916000701d501eaed02000501d50133eb1cc3250aaf07001901d5011e9e010200001c9902000ad127a3098601f5c49488dae351ec86d89ea14dd6acebf7a348c691f5829519f28ef9a7e11897b0d1d6870fc4bc95cb8709f687b2bdb50596e9b1eead02ada4a2a6c301b4e2c7e3f558b89fcbcd2b859797e5188fabc39508cdeb84e108858ec18702c5c7f3c702b7d8839101c3ab92910182a8d1f5418eb0db1dccadb511e181d308f3f1bb049d98e302b6f0b36c9ec767d0911ffdd11ecf971398970ca0e5068feb02f49301d5e368cb35951cc3260ad10a9709c10983038101e701a5694d372321150f0b07050301131c98010200001bef020505111f12050117010f060318020b09010212050200001bc7020100001b93020e020215140d121a0319250108030e051b8d021208040517020711180b230218020a0101030401020116050400001aa7021e0402160101290711041603021805070a0312051aa10210040417030e0a0e1f01020b270b0903100504000019ed02111c191901070b061802080806010e0519eb020302f200290101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block31 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1217component_11Block10 (.cons rankEight1155Head1217component_11Block9 (.cons rankEight1155Head1217component_11Block14 (.nil))))))
      21 2052 0x80bc001def7aab0a9d74aa7e3bae39d0c00060bc601060bcc0115f1eeb1c4a70e8db8a990eb09b0e6959da31200070bc60191c6cc86b70500060bc6015086e7e8ad278a8aeed115eacaedf50f00050bcb0107b5b9d9d70500060bc601a6d8b1e70400050bc60174c3e0a53af889fb1ce2dbf71089bcf308b5dced1400050bc601a5f6b5699c9d61fce709001b0bc6012501001c0bc601c1010100001eb10700090bc601dfa2ccd9acf94ab699c8b9d30c00060bcc01060bd20115f68e98b0a90e9096dde5a509b2cf9cdded1200070bcc0191fbd7f4990500060bcc015096accac32791d5d9df15eee99ffb0f00050bd10107b6f1fcf90500060bcc01a791cae90400050bcc010501cb0183c2951ce8a6d9108ccc9d08b7ae830f00050bcc01a6afbb69b0d3628fe909001b0bcc012501001c0bcc01b001000c0bcc01e0a4b3d4b6df4ae1bbf1bcf50c00060bd201060bd8011682edccf4af0e98b1fbe2d309b88ab39fcb1200070bd201939afbbdbf0500060bd20150c4faf18527a8b69b8915fbc4b68d0f00050bd70107bb9ae6df0500060bd201a8bd95ef0400050bd20174c3e0a53ba5eae31cf986ff1095fa9b08bca1c51400050bd201a7dacd69edf562c8ef09001b0bd2012501001c0bd201fd0100050bd201fb02000ad127a7098601e683fb8deea14cd6d3d9fa8b48e2d2e6f7e118a0f0f7d2cb16cb8aa1a0d10ec6f6fafead09d784b2e9b504ecfcfeaa8f029aa1c587c101a9addcd1a752cd8bf5fb28a9aeb7f716c3c988f30888a2f1cb07d3d7bea102c6c7ea8b02b089bf9101c3f7f2ed74c3e0a53ce8a69d1dd7fe8110cafee508d885bb049eedb702afa4b36cc98b658c911ffdd11edb9b1398970199000701ce01f49302000601ce01951cc3250ad106001a01ce01fa01000501ce01d3020200080a9c01e785e288f8874d81f682fdad0c00060aa201060aa80116d7e9d5e4d70ecf9298fbdb09dcbfc9ab931200070aa2019bc0e8d0e70500060aa20152fbda9cbd28c08ef9a116d0a49f850f00050aa70107d880a8870500060aa201b1b58a970400050aa2010501ce018aceeb1de8dea710d4ace308dcf8fd0f00050aa301b0cfc56d86ad65c59709001b0aa3012501001c0aa301d2010200001bab02000add27b3098601e887c98481ed4dad98ac80cf49b4e392ddad18bca1869f8f16e4c98aa8dd0ed7adb6f98909e1fadfecf104f2b9e7d383029ce08c9a8d01aaeceddcbb53aaa8c2ff28d6efbacb16dcffb5970891aff28f07dca991ed02c9b8b0cf02b2e0d59d01c5d583c974000501cb01acf7b91df9becd10dddae108e1ecbf04a3d28b02b1fad76dc3cf65fe9d20a1dd1edb9b13adeb26000701cb01f7b702000601cb01d11cc3250add06001a08d501aa010006059701e527bb098601e9b4d2a88ef54de6f0e2daa749ebc3aff6b518cec18ffce716f5c8a5d8e50ee2a789caf109e99efdef9904f68d8398fb029eb4bbd19501abeca3e3f353e8bbcbd728f59ae78316edf8fdaf0897b8c7e707e28a9ef502cbae8aa702b4c5b9a501c6e8b9b17d92e7a73ddad8a11e8fe9d510ea988908e8b19704a6eac302b3deef6e95a766caa520b9e51edb9b13bca30195000701f801f9cf01d6b770a935f91cc3250ae50e001901f8011af7010100001a8d08002207a7011ec102000aa726fd098601efb5cafaffed4fe798feaacf4bdee496dbad46c399cdd497199fcc87c98f17c188c4c6dd0f92fab7df8906f1ac8288a704d9e88ddaf902a5e480d88d01a490e0eaa155fccb8cff29fc808ccb17b9a08f9708b2b39c8f07e8b5afdd02bcbdf39d6b000601d401bdf1f8ab7ea5f0e33fa5fdb91ce2dbf711a1d0e114000601d4018d9102000501d4019c9d68a1d91effa71edb9b12ccb10e000701d401e8d502000601d401c31cc3260aa706001a01d401c0010200001eaf02000aa926ff098601efe486ed9b834ff6d7cf89814bedbde6e7c346d0f1d4fab919a4bfa2a2c117c5d0c6fe930f95f2e1aea706f2d789aca904dadcf4ccb702a69d838ee301a4b0ceac8f568da2f8d12a8492ddc517bde6cfb908b483dfc107e9f7c59302bcfba9d370000601d101be96e5e57ebeb2ad3fb2a1f71ce8a6d911a4fdcf14000501d1018ef39f03000501d101b0d368a1d91f85a91edb9b12cfff0e000701d101e99b02000601d101cd1cc3260aa906001901d1011eae01020000000aaf2785098601f0efbac3ecc550a593c1a4974c99cad78c8546f9f9eaed9f19b398f2aed717d3a8cea4b50f9edbde9c8106f6d89f98af04ddbba9a0f102a7c88ab2e501a59096f1d956bfaabbc72a9ccad0b317cbba909f08b8f5a9d707eebe85b502beb3ccf56e000601ec01bf85ae937f87f78b3fd78fb11cf986ff11af849914000501ed0191a5c902b8e58b69edf568a1d91f97af1edb9b12dae916000701ed01eaed02000501ed0133eb1cc3260aaf07001901ed011dfb02000501ed01f902030302010d05011b020375191824020b10051bf302030000000ad727ad098601f890e8b08bfd52daf89083ff4ebfcb98ffbd498bdafceac71a959988aabf18aec8fef8ed0fd9c29eccd909fdef84eb9d04efdbb2fec902b0bcbaf89d01aa8da596f1598d87a4af2bbfbfa3bb18a6bc95c708d9bfedbf088ce9b1ed02c8808dad02b9cdacd901c4e6bb9b0182f296d341cce9891de8dea711f285b108faf2d304a19fe102b8e58b6d86ad68a1d9208fd71edb9b13a3810ca0e506929f02f5e501d6b768cb35b31cc3260ad70a9b09c10983038101e701a5694d372321150f0b07050301131bd1010100001ba902150d1a12060e041d300e0b010c051ba3020300001af7020100001a8b0201028d002b0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1849,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2138 0x110613141c17190c0b1009010c0d00070df90110bf02000ec52b95098613e7d0fed5bf0980c7dcbe9106cd9affc795038097f494db01e6c1c5d99d78dfa4c18336f190cc8d20f789fabb0afd83a8e90ab5b99afb09dfad878f03bcbddea9039fe4ad8501bebf83ed71b2d28d3bb2f4935d000501ac0199c2cb03000d01ac0193e3a960d1d52bddc51ec99512def90ca0e5069fd315000501ac018b01000601ac01210ec503001a01ac01be01000602df01cb2b9b09860984a3aeb6bf06cff7e6a7fb0381b6ba929501e7a0d68af379918eceed3787e3de832184d5b8b50b81c792e70ab9dfbff509e3afe8a103bdf595a703a18ff88b01bf8dd2a371e1b8833bcbb5dd52000501b301a09aa503000e01b301a0a760d1d52befcb1ec99512e6d70e000a01b301dae502000801b301cb01001a01b301b70101030007048e01b302000ecf2b9f09860986e0bab1b306d1e0aae8bf0382a093bb9101e7e08bd6d779b2aad8893796f0bfa7218ddd8cb10b84c9d9bb0abcceadf109e686fead03beefb9fb03a282aa8f01bfc286c77280d1a73bdbe1b956000501ac01a4d4e103000e01ac01c8fb60d1d52bfbcf1ec99512ebeb0e000b01ac01a101000801ac01cf01001a01ac01b2010006048e01d12ba109860987ff80aeed06d2d4cd88e10382d5808fcf01e7ffe6bcc979c2f8dcd7379eb6eff92192a0f6af0b868afce50abe85e4ef09e7b2c9b303bfaccca503a2bbc39101bfdca0d972909df93be3f7a752000501af01a6f1ff03000d01af0194dda560d1d52c81d11ec99512eeb50f000b01af01bf01000801af01d101001a01af01af01000505ba01ab02000ed52ba50986098abc8ca9e106d4bd91c9a50383bed9b8cb01e8bf9c88ad79e494e5f337adc3d19d219ba8caab0b898dc3b90ac0f4d2eb09ea89dfbf03c0a6f0f903a3adf59501c090d4fd72afb79d3bf4a38356000501b301abacbb03000e01b30185f960d1d52c8dd51ec99512f3c90e000a01b301dbfb02000801b301d501001a01b301aa010200000107008110a902000ed72ba70986098bdad2a79b06d5b1b3e9c70383f3c68d8901e8def6ee9f79f4e2eac137b58a81ef219fecb4a90b8acee6e30ac2ac89e909ebb5aac503c0e483a303a3e78e9701c0aaef8f72bf83ef5c000901ac01adc9d903000e01ac019aa360d1d52c93d71ec99512f6930e000a01ac01dc9902000801ac01d701001a01ac01a8010006048701e12bb109860991f3b09abd06d9f6df8af10385fbe5b3bf01e9fdbcebd97ac7e981c737dae9f58921b6bfc69f0b929597b50ac9c19cdf09f28fa1e303c395def503a6858ba101c1adf1e9738d83894e000901ac01b8dbef03000d01ac0195fff560d1d52cb1e11ec9951383850f000a01ac01ddaf02000801ac01e101001a01ac019b01000505d3010eed2bbd09860999aad48b9906dfb0acccbd0388b8f1aeb301ebbbddcf857babbd9d9b38889098f521d1d6c2930b9b9cebb10ad28de6d309fa94e48703c684ccf103a8dca1ad01c2cb8ed573eacef54f000901af01c68ba303000d01af0196f9f160d1d52cd5ed1ec9951392c10f000a01af01dee302000801af01ed01001a01af018d01010000108702000ef32bc30986099d86a683c706e28d93ada30389d7b7abed01ec9aee80db7bdda7ab85389ee3aaeb21dfa2808d0b9fe0d5af0ad6b48bcd09fe97c59903c7bc83ef03aa87ecb301c399dd8b7499b4eb58000901a601cce2fd08a782a707000a01a601b6ef60d1d52ce7f31ec995139a9f0e000a05bc01dfbd02000601a601200ef303001901a601108602000505bc010ef92bc9098606e4e9fa8e89038af5fda9a701ecf9feb2b17c8f91b8ef38b5b6bce121ecedbe870ba4a4bfad0adadab0c70a829aa6ab03c8f3baed03abb3b7b901c3e8abc174c89ae149000901d201d3bad708a7aafb07000901d20197f3ed60d1d52cf9f91ec99513a1fd0ca1a112000701d201e09702000701d2010ef902001a01d201ff01010000020506120f09181201050b3e0c000000120d050e19080118150201120618060d05011228000a069b010f8b2bdb098606ed80aeb0bb038ed1cfa1d501ef97afc7b37da4cfe2ad38f9aff2c32295cff7f50bb1effda70ae7cd9fb50a8ea2c9e103cd99dfe703afb698cb01c5d496e375d4ccc349000901a601e7c1e508b1abd107000a01a601aae760d1d52db08b1ec99513b9970cb08311000801a601a501000801a6018b01001a01a601eb01000603df018d2bdd098606edf4d0d0dd038f86bbf69301efb78aada57db59de6fb3980f6a395229a93e1f30bb3b1a0d10ae984d6b30a8fce94e703cdd6f29103afefb1cd01c5eeb0f575e49995480009019e01e9df8308b2b9f7070009019e0199bf9160d1d52db68d1ec99513bbe10cb1d5120007019e01e2c3020006019e011f0f8d03001a019e01e9010100000fd902000f9d2bed09860392ada19a8301f1b4e0dcb57eba8e8beb39bda9a8a522beb2b1e30bbfbbbba10af4c08ea3340007019b01b8f9dd01c7c0828576e0fea50c0009019b01fbc8f308bbaca707000a019b01e1e160d1d52de69d1ec99513d0b10e0014019b019d01001a019b01d801020000000f9f2bef09860392e28deec101f1d4bbc2a77ecadc90b939c4efd8f722c2f69be10bc0fcdecb0af5f7c5a1310006018a01b3f292df01c7da9c9776f0caf70d0008018f0110fde69108bcbacd080009018f019af68b60d1d52dec9f1ec99513d2fb0f0012018f011d0f9f03001a018f01d5010005018f010fb52c8509863a97f5effd22f4e0a9cb0bd1cae3990b85d9a28b06e880f1ff03d79de0d902a2d5d0d501c9fabbdd5e9fc6c53a9190911ab6aa9f1196a7db08c8d7ef03e398a902a1f4ff019cd5d960d1d52eaeb51ec99513efa90ca0e5068ed102e3df01d5b96fe732e91ebf1b0fb50a9509c10983038101e701a5694d372321150f0b07050301130fbf0101018c00350101000100
      (by decide) ⟨924, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1747,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block32 (.nil))
      27 1848 0xdd32aa309861eff96dbf88f12cca79dc88908b9fac7cfa70699b7df988302e8d3c2c58d01d8b28ea9bb71acc4baa533c2e4f7cb1ef4efe1ad0aa6facb8f09e3e1dced0992f8d1b903a1a0c9cf0386a89b9301b2e9b1eb71e5fce73bcde5f960000501e001a0eda103000d01e0018adccf60d1d52986d309001a01e001d301001a01e001e701010000040c030510034b011818010c04090e0000001002130626035b1e39090c0123000b0c84010dd92aa909861f8ce6dddc8d12d4bdd1eabb08bdd699c7d5069c94c5f8e902e9f288c2c701d9919edb9171deaec88f33d9b889c11f82bb9fa70aabbeb58d09e88881e70996fbb2cb03a2d880cd0387d3e69901b3b880a1729880953be8808b5f000501b801a8808303000e01b80199cd60d1d52998d908001a01b801d901001a01b801dd01000507a5010ddf2aaf09861f9ab6dfc08b12dcd4868ced08c1b1ebc083069ef1acd9cf02eb90cec08101d9f0af8ce7729098d5f933f08b9bb71f9086dda10ab0829f8b09ecaea6e1099afe93dd03a48fb7cb0388ffb19f01b486ced772ca83c35b000901b501af92e503000d01b5018bd6cb60d1d529aadf09001801b501220ddf03001a01b501d30101000011b702000df12ac1098612f597a2f48308ccc4e1a98d06a787e0fc8102eeeca0b8af01dc8de0a1e973a5d6ffb734b484d1991fb8e9978f0abdcddd8509f9a195cf09a786b79303a8b5dcc5038d8292b101b5f2b9f973e08dcd5e000901cd01c4cb8b03000e01cd018dc560d1d529e0f108001a01cd01f101001a01cd01b601020000080505080d0348144b0117012a1e12071016000805e801ad02000df72ac7098612fdadd796b508d0a0b3a1bb06a9e4c7dce702f08ae6b5e901dcecf0d3bf73d7c18da134cad7e38f1fc6b4d5890ac291c78309fdc7bac909ab8998a503a9ed93c3038eadddb701b6c188af749290fb58000901b501cbdded03000e01b501cac360d1d529f2f708001a01b501f701001a01b501ac0102000011a702000dfb2acb09861382e7a4d88108d2ddbf9caf06abcd8c9dab02f0f4bfdee501ddaca69fa373f8dd96bd34d9e4c4b31fcfbca9850ac5948dd70a80b6a8c509ade0aeb103aae7b897038fa08fbb01b6f5bcd374b3bdef5e000901b601d0bfd903000d01b6018df39760d1d529fefb09001a01b601fb01001a01b601a60102000001070081000dfd2acd09861385c48bb8e708d3fc8599e906acc1aebdcd02f1a9acb3a301ddcc8185957489ab9b8b34e1aaf5851fd48093830ac6d5b1810a81eddfc309af8bf9b703aba4cac1038fd9a8bd01b78fd6e574c494a95f000901b201d2f0cf03000d01b2018e87c160d1d52a84fd09001901b2010dfd02001a01b201a301000507e2010e892ad909861395f0f3fdcb08dbb3a98ac506b1fafbff9902f3e6b8ae9701df8aa1e8c174ecffb6df358ed198f11fef978ef70acfdd84fd0a8abaa9b709b791bbdb03ae93b8bd0392b0bec901b8acf3d175a89b8555000901cb01e1969303000e01cb0181bd60d1d52aa98908001a01cb018901001a01cb01910101000015035410050909080118160101010e14000701dd01118302000e932ae3098613a3c0f5e1c908e1cc86fde706b6c0a7a0c302f5eed7d4cd01e0a8e7e5fb75c085cde535b4b18c8b2085eaa0ed0ad7a3b5cf0a91cfbcad09bdebb2f903b0c5948f0394cebbd301b9aff6ab75fbcba73a91905c000604e501ed8ae103000d01dc018fe78f60d1d52ac7931ec99512ab0e000504e5018ed102000501d9010904e5019301001901d9011182010200002103111a04061317012b08030f01010210000000040103141e0e132724050625000d0389019f2aef098613b3eddea6ad08e983aaeec306bbf9f4e28f02f8abe3cfc101e1e788c9a776a3d9e9b935e1d7aff720a1819ce10ae0ab89cb0a9a9c86a109c5f0f59d03b3b4828b0397a5d1df01bacd93976f8aa1f73a97d4e958000501b201ef979103000d01b20190e18b55e5c32aeb9f12adfb0ca0e5068fa902e3df01d5d118000801b2019f01001a01b201f10101000010e702000ea72af7098613bee0f9a9c508edfdc2e4ab06bfcafde39702f9ff96a1b901e2e5f3e0ef76e691fbf135fff0f2bf20b390c4d90ae6b096f30a9ff9e29909cb9fa1b503b5a8cbb303998ab5e701bbb5fbdf6fc8d4bf3ab8aca11ab6aa9f0ff88c896a000d01d70191b2b355e5c32b83a712b8a30ca0e50692e102e3df01d6c918000601da01200ea703001a01da01e60102000012090303025424100814030101010e0000000606270430092601120104020c24000a01b9010eb72b87098613d4c7afaff508f7f1f2cffb06c6ed8fe5a702fda5fbc5a901e4e3ca8fff77eb82a0e136bca3f7cf20d7af94c90af2bab1c30aabb59a8909d5fbf9e503b991de83039cd3fdf701bd87ccef70c5b9cf3af9db911ab6aa9f1089f5f908a782a703e398a902a1f4ff0192d58360d1d52bb3b71ec99512ccf30ca0e50699d102e3df01d8b96fe732e91ebf210eb70a9509c10983038101e701a5694d372321150f0b070503011310d1010101af002d0101000100
      (by decide) ⟨873, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block33 (.nil))
      25 1996 0x13c302000ce529b509861d85b190cf8911b6b789fc9f07f5eabedbb105e7bd83a9b502d1f8ea9ebb01cae28cc5bd6a9b80bce330a3c684ad1cfbdd9c9b09d3f4b4890994f98cdb08c99bb1ef0386fdd9c902eddebba501dbb8d6e36ad0e9f15f000501b801acd5c503001101b80181fec955e5c326bbe5178aa30c000701b801a68502000b01b801e501001a01b8010508f301139502000cf929c909861db2e6c19cad11d1d78dc49b08829bfac1f505f0c7d9ec8902d689a8eba701cd9f98c0b16bc18ceaef30ef85eae11da983c08709e38195ad09a3a3b2c708d6cfa0ab038be190ed02f29ab5b901de8fecef6bf7cab55f000501cb01ddd8d903001101cb0183c9ed55e5c326f7f917aeaf0c000701cb01ab9902000b01cb01f901001a01cb019401020000160d13112b0c181d070407020c12000a0985010cff29cf09861dc0b6c380ab11d9edc1e6cd0885f7ccbaa305f3a4c0ccef02d7a7eee8e101cdfea8f2876bf2f6f8d93185d8fcd71db6cefe8109e7c4ffab09a7c9d7c108dad281bd038d98c7eb02f3c680bf01def6e6d96ca9cde35b000501b501ecb39f03001201b50186eb55e5c32789ff17b9990b000701b501ac01000b0985010cff02001901b501138702000601b5018329d309861dc9c199c2ff11dfa78fa8990888b4d8b59705f58d858db302d891c891dd01cebddebdeb6c949381f53194e5ddfb1dbfd6d1fd09eac7c5ff09aab8c5bd08dda997c9038e92ecbf02f4b8b2c301dfbbb7f56ccafad75a000501b501f69aa303001201b501afbf55e5c327968317c0b50b000701b501ade302000b01b5018301001a01b501070bef018529d509861dce86c4e4a911e283f688ff0889d39eb2d105f681a7add502d8c6b4e69b01ceddb9a3dd6ca4e186c3319cac8ecd1dc49abbfb09ec88e9a909abeffcbb08ded4e2cf038ecffee902f4f1cbc501dfdde0c36cdbd1913a9190911ffb8de562001101b80184c3e955e5c3279c8517c4830c000701b801aea502000b01b8018501001a01b801fb0101000012cb02000d9d29ed09861e84c6cbf4a11282ddc792c70898c1e694890680f4c2b0ed02ddc0ccdc8301d1d9faeab56dec89bdeb31f6f8d6a51dfac8b3e309fe9891a109bd8990a308eedfe7970394addae102fa9ff7dd01e2f9c7eb6ea3dec964000501ce01b5f7fd03001201ce01b7e155e5c327e49d17efab0b000701ce01b4bd02000b01ce019d01001a01ce01ca010200000b0b332703010506121303150512000903960112c302000da129f109861e8dd1a2b6f512889794d493089afef28efd0682dd86f1b102deaaa684ff01d299b0b6996e8da5c787328685b7c91e83d087df0a819ad7f509bff7fe9f08f1b6fda30395a7ffb502fb92a9e101e3be99876ec58bbd5f000501b801bfdf8103001201b801e0b555e5c327f0a117f6c70b000701b801b5c102000b01b801a101001a01b801c20102000012bf02000da329f309861e9296cdd89f128af3fbb4f9089c9db88cb70683d1a991d302dedf92d9bd01d2b98b9c8b6e9df3cbd5328dcbe89b1e8893f1dd0a82dbfb9f09c1afb59d08f2e2c8a90395e591df02fbcbc2e301e3e0c1d56ed5e1f73a91909120c4d2c30fedb2f970000d01dd0186f4df55e5c327f6a317fa950c000601dd0103b68303000b01dd01a301001a01dd01be0102000015130c142b051818021005020c000000110a0315090e1c06181b121209010e24000a0790010dad29fd09861ea8f1a5fef11298c3fd98f708a2b695ffd9068896d4b2fd02e0e7b1fff301d3d7d199c56ef0f9e2db32b3abdbb51e9ee783d30a8aa2abf109c8c4c89308f9bcbfc7039896edb102fde9bfed01aef7c1956fa992993aa7eb871ab6aa9f0ff3cbdf67000d01b50187dab155e5c32894ad188c9b0c001401b501ad01001a01b501ab01000601b501b92a8909861ec491a9c6ed12a8f0e5dddb08a9edb9f0b5068dd0a1f4c902e3a4bdfae701d595f1fcf16fd4cdfeaf32e0d1ffa11eb9fdffc70a93a9ffed09d19192870981c281eb039b85dbad0380c0d5f901b094de81708d98f53adc9fab5e000501b50181f1a303000e01b501d4ad55e5c328b8b918a1ef0b001401b501b901001a01b5019501000601b501bb2a8b09861ec8d6d4e89712abcdccbec108ab8bffedef068ec4c494eb02e3d9aacfa501d5b5cce2e36fe59c82fd32e898aff31ebec1e9c50a94eba39709d2c8c9850982edccf1039bc2edd70380f9eefb01b0aef893709defaf3ae4fdb15e000501b50184a29903000d01b50188e8d755e5c328bebb18a5bd0c001401b501bb01001901b501129102000601b501c52a9509861edfb1ad8ee912b99dcea2bf08b1a4dde191069389efb69502e5e1c9f5db01d6d492e09d70b8a29a83338df8a38d1ed594fbbb0a9cb1d3e909d9dddbfb0989c7c48f039df4c9a9038397ec8501b1b1faed70f19fd13b90d3cf5e000501b5019096e703000d01b50189cea955e5c328dcc518b7c30c001401b501c501001a01b501ff01000501b5010dcd2a9d09861ef1c6da949112c490e9a5d708b69ef5d6f90696daf8b79d02e7b4fcc7d301d7d2fdf7e570fadaacbb33ac91e5d51ee7a4a3b30aa2b6e19109dfbbb7f3098ef5f0a7039fe992d10384fcd08d01b29ae3b571b3f9b93bb3cbe71ab6aa9f1099dabf08a782a703e398a902a1f4ff018a9fd155e5c328f4cd18c5fb0ca0e5068ed102e3df01d5b96fe732e91ebf210dcd0a9509c10983038101e701a5694d372321150f0b070503011311f1010101b200310101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block34 (.nil))
      33 2523 0x15af02000c8d28dd09861bbdc6a194d110bec3e0d9970be3c2d7adb507bfaab7cbb905bfc1a09ddd02bfe3bd999301bfeef1c2a564c096f1fb2dd7ada8951bb4b4e4f30991bca1d108d5f299b34d000601bc01f1fbb39104000601bc0194a8e6a149ff8a9d21d184d3149782e50ac981bb14000501bc01d996e77b80916d99a724b38d1ec99515ebbb12000701bc01a7c702000601bc01c11ebf220c8d06001a01bc01ae0100050ef901a302000c9128e109861bc6d0f7d7a510c3fdae9ae30be7b4fcb7d907c1e7c3c6ad05c1a9e4dea102c0cd96c28f01c0aea78e8964e1b2fb972de6ba89b91bbdbcb8ef0994bee8a508d8e187af4c000601c001f2f5d7e504000601c0019efbca9904000901c0019dd8c90accc0d707000501c001da88f37ba8e56dbdb324bf911ec99515f2d712000701c001a8d302000601c001d51ebf220c9106001a01c001a201000801c001159102000c9728e709861bd4a0f9bba310cc93e2bd950beda0b4878f07c5c395bedb05c486cbbf8702c1ebdcbfc901c18db7bfdf65939d89812dfd8d9baf1bcb87f6e9099982d2a308dd87aca94d000601c001f4ad8ee304000601c0019fca98cf04000901c001a7d99f0ad1dfc107000501c001dbb4857be5e36df3c524d1971ec99515fdc112000701c001aaa502000501c0013cf31ebf220c9707001901c001159002000901c001f902000c9f28ef09861be6b6a6c0cb10d786fdc0ad0bf584fe9bd707cabdadb4c305c7d7d4c08f02c3bf8f91c101c28ca2d7a765d5d59bb92e9ba6ddf71bdd979ee1099f87dfcb08e2e588a14c000601c001f6a1d88b04000701c001b3819703000901c001b584e70ad8ddf907000501c001dd989d7cb78b6ebbdd24e99f1ec995168bf912000701c001acbd02000601c0019b1ebf220c9f06001a01c001f80100080c8e0114ed02000ca328f309861befc0fd839f10dcc0cb81f90bf8f7a3a5fb07ccfab9afb705c9c09980d302c4a8e8babd01c2cbd8a38b65f6f1a4d52eaab3bf9b1be69ef2dd09a28aa69f08e5d3f69d4d000601d201f79bfcdf04000601d201a0e7b5bb04000901d201bbdacb0adc9d9507000501d201de8aa97cdfdf6edfe924f5a31ec99516939512000701d201adc902000601d201af1ebf220ca306001a01d201ec01020000100f1124181005033004060d0112000908fd0114d702000cab28fb09861c81d6aa88c710e7b3e685910c80dbedbac307d1f4d1a59f05cd91a281db02c5fc9b8cb501c3cac3bad366b9a9b78d2ec8cd81e31bf8ae9ad509a88fb3c708ebb1d29506e880f1ff02f990c68702a2d5d0d501a1d09e834fa2fedd29c38bc314c986930ae39bcd05a4bbd302dfeec17db1876fa881258dab1ec99516a1cd0188000701bd01afe102000601bd01d71ebf220cab06001a01bd01d601000604ba01af28ff09861c8ae180cb9b10ecedb3c6dd0c84ce92c4e707d4b1dda09305cef9e6c29f02c6e5f4b5b101c489f986b766dac5c0a92ed7d9e3871c81b5eed109ab91fa9b08eea0c09108a582c7cd02fa8aeadb02e1d697ef01e2ecf39d5c000901bd01b490bb03000901bd01f4c0c702a1f4ff7dd9db6fcc8d2599af1ec99516a8e916000701bd01b001000607bf013deb1ebf230caf07001a01bd01cb0100050c8f010cbd298d09861caac6afb4c110fff782eca70c929e94a8e507dd87c78ea905d5a7d6a48d02c9d7ed84e301c5e7f4cfd567cee7e0cb2f8cc6b7c51ca190d4c309b5daf1c108f8a4c18308aeb3d4f702fdb6eb8102e4e6c6fd01e4edd9e75d000901c001d8e8a103000901c001fa888502a1f4ff7ee88170cab725c3bd1ec99516c28b16000701c001b4d702000601c001b11ebf230cbd06001a01c001a501000502f7019b02000cc1299109861cb3d185f7951185b0d0adf30c9690b9b38907dfc4d3899d05d7909ae4d102cac1c6addf01c6a7aa9bb967f083e9e72f9bd398e91caa98a8bf09b8ddb89508fb93aeff08b18aeb8302feb18fd502e5d8f98101e5b789b360000901b701e3a5f503000901b701fbd3a903000501b70190d570eec325cfc11ec99516c9a70e000701b701b5e302000501b7013ec51ebf230cc107001a01b7019a01020000000cc7299709861cc1a187db93118dc784d0a507e3a0a581cb05d9ed81c5b702cbe08cab9901c786bacd8f68a1edf7d12fb2a6aadf1cb7e3e6b909bda1a29308ffb9d3f908b58dcc9502ffe8c6d302e784c48701e6a590e55d000901ba01f382b303000a01ba01849f02000501ba01cdd371a4d525e1c71ec99516d4910e000801ba01a701000b01ba01c701001a01ba018b01010000148702000cc9299909861cc5e6b2fcbd1190a3ebb18b07e4beeaff8505dae1a3e5d902cc94f8ffd701c7a695b38168b2bbfc9f2fb9ecdbb11cbca7d0b709bee2c5bd0980f18af708b6b9979b0380a5d8fd02e7bddd8901e6c9e8cb60000801d00120f8a19d04000801d00104fee9f102a1f4ff7fe1fd71b6db25e7c91ec99516d7df17000701d1019ee902000b01d101c901001901d101148601020000150c02191701061c0b0218013013000904d40113fd02000ccd299d09861ccef189bf911195ddb8f2d707e6fbf6f9f905dcc9e8a69d02ccfed2a8d301c7e5cafee568d3d885bb2fc8f9bcd51cc5afa4b309c1e58c910983dff8f308b990ada703819ffdd102e8b08f8d01e79398977cc9a2c93a9190912182def167000801bc010580b59504000601bc018ad171dae725f3cd1ec99516defb0e000701b9019fed02000901b901220ccd03001a01b901fc0102000001070081000cd329a309861cdcc18ba38f119df3ed958907ead7c8f2a705dfa6cf878302ce9d98a68d01c8c4dbb0bb6985c293a52fdfcccecb1cd2fae2ad09c6a8f68f0988869ded08bd938eb90382d7b4cf02e9dbda9301d983e9a569badfe765000501b80180c5f303001201b801c7cf55e5c32685d316e9e50b000801b801b301000b01b801d301001a01b801ed0101000013e902000cd529a509861ce186b6c4b911a0d0d3f5ef07ebf68eefe105e09af1a7a502ced284facb01c8e4b696ad69969097f32fe792ff9d1cd7beccab09c7ea99b90989bdd4eb08bebed9bf038394c6f902ea94f39501d9a691f369cbb6a164000501df0185b9b503001101df0180dbf955e5c3268bd516edb30c000701df01a1f502000b01df01d501001a01df01e8010200000e080222080a290f0c1308010d080e00000013040433141101042a01081404010e26000a01bc010cdb29ab09861ceed6b8a8b711a8e78898a107efd1e0e88f05e2f7d8888b02cff0caf88501c9c3c6c88369c7faa5dd2ffde691931ce58a8aa509ccae83b7098de3f9e508c2c1bad10384cbfdf702ebc0be9b01da8d8bdd69fdb9cf3a9190911f9493fb0fedb2f908a782a703e398a902a1f4ff018198f755e5c3269ddb16f89d0ca0e5068ed103a3bb01d5b96fe732e91ebf210cdb0a9509c10983038101e701a5694d372321150f0b070503011313d9010101b200390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block35 (.nil))
      23 2192 0xbc9289909861aa390e2a7bd0fe1f0bafe8b0ba1abe0fed107959beca28505a0d093d4d903e0b9a0aa9b02b1decee0d702a0a2acffdd01b7b8e2ba81018383fd9793608bb9d59f3d92f693ab2bd6d4b2b11a9ab2d1b708de90f0bd08a595cbf707e0d3d49b660006039301e1dcc3fd02caf19c890900070393019df5cb01c6c3f79f080007039301cc9d91018de7b0cd7cc9a2c960bc92c55a9ef0b14fa2fedd46dfa7994296d2b53a91909132c489db2fa2baef29c38bc3209486971ea8ec9d1e8aa5bb1caea3a91ab6aa9f18f586f513a5d0c1128696bd0fedb2f90de482d30cf290870ba9c8fb0a8dcedf09ba8be304cc80f102ca839b75ccfd6e818922e6c91ec99514f0df7f000702c70194fb02000602c701ed1ebf400bc906001a02c7019f010405011409041005040b00053c010418020b050414050bcf0207040601190715040101020101011d02010801010102020218050426000608ea0116021827060315031a0c0502010101011400000014000607830106028801cb289b09861aa7d68dc8e70fe4cda1def10ba3a4f3c3e30796bab29fbf05a1c4b5f4fb03e18ca6c1a102b293bbb59502a0d4978dc701b7d8bd9ff301839ad0a989609c87d9ed3d9dbf8ad12bde9ae3831a9ef6bbb508dfd293e708a6cd82f507e1ff9fa16400060ac501e299d6a702cbaab58b0900060ac001d4c2cdb101c6e69fed01aeb3b0b30197e6b7a3018dfff29718000501e501a28acf2099cdd51289a5e709bbdcf904cce6c302cabca175e1a76e948b22eccb1ec99514f4ad26000701e50195c102000501e50139f71ebf2d0bcb07001a01e50197010100001a26130f1b020512031d0a0d0c12000b06f001cf289f09861ab0e0e48bbb0fea86efa0bd0ba79798ce870798f7be9ab305a3acfab5bf03e2b2b2efad02b2fd94de9102a1b7eba99b01b897f2ebd70183c7f6ccf560bda3e3892beda7c4a71aa7fe8fb108e2d4dabb08a9bbf0f107e4d6b5ad02e393fafb02cc9ce78f01d58bfcfd6e000501d201b8fb8320a4dcd1128fc4bb09beffa504ceb1e702cbaead7689fb6eba8f22f8cf1ec99514fbc926000701d20196cd02000601d2018b1ebf260bcf06001a01d2018701010000178102000bd128a109861ab5a68face50fece3d681a30ba990ab9399079a968497ed05a4a19cd5e103e385b986b302b3b281b2cf02a1e9d5b78501b8b7cdd1c90183dec9deeb60cdf1e7d72bf4edf4f91aacc1f9af08e495fde508aaf3a7ef07e68280b302e3d18da502ccd6809101d5b0d4e378000501d201c4b39d20aaa48f1292d3e509c0d0bb04cf97b902cbe7b3769ea56ecd9122fed11ec99514ff9726000701d201979302000601d201951ebf260bd106001901d20117800102000016f102000bd528a509861abeb0e5efb90ff29da3c2ef0bad82d09dbd079cd39092e105a689e196a503e4abc5b4bf02b49bdadbcb02a2cda9d2d901b8f7839dad01848bf082d760ef8df0f32c83fad69d1ab5c9cdab08e798c4b908ade295eb07e8d996bf02e4cbb1f902cdc8b29501d5fa84af79000501cd01dba3d120b5b38b1298f2b909c3f2e704d0e2dd02ccd9bf76c6f96ef395238ad51ec9951586b326000701cd01989f02000601cd01a91ebf260bd506001a01cd01f001000506db01070081000bdb28ab09861acc80e7d3b70ffab3d7e5a10bb2ee87ecf307a0aee28b8f05a8e6c7f78b03e6a4d7f9d102b5baa0d98502a3e2e7fc9701b9d693cf8361a0f7fedd2c9acde8931ac3958ba508ebdcaeb708b288bae507ecdbf7d102e682e8f702cef3fd9b01d6e88be17cc9a2c942fdcc9f20c689c512a2a0b709c8e6a904d393d302ce84d17783f76fac9b239cdb1ec99515919d0198000701ef0199f102000501ef013ac71ebf250bdb07001a01ef01d9010100003e040204180f0d141503180610020d0a01011200000016051b16020c0c0e04260c040f050401102c000b01e301e728b709861ae7a0eb9bb3108ae0c0aa850bbec4f78bdf07a7e685fbeb05aea095b8d703ea96fd83f502b7f7acd3f901bb94b4b2af6284cc9ab12cc7f48bff1adeac879908f4e482b308bad584d902e8f1d6f302d1cb93a701d8c49ac50190d788a34896de9720e7b6b913d7d3ef0aa7e8f172000501e301d0daf577fdf3709ea723c0e71ec99515a6f112000701e3019d9502000601e301831ebf230be706001a01e301ad010100001101140530740329070e06060c00000010041c3e1c15090e0a010a20000a03a7010bf328c309861b82c0eee3af109b8da8eee90bca9be6aacb07af9da9ecc705b3d9e2faa303ee89a28e9902bab4b8ceed01bcd2d595db62e8a0b6852cf59aafeb1af9c3838d08fdebd6af08c3a1cecd4f000601bc01ebe0c4ef04000601bc0191ea91df48e08de32188e3ad13ebd59b0ab2a6c514000501bc01d3b19978f7ef6baed923e4f31ec99515bcc512000701bc01a0b902000601bc01bf1ebf230bf306001901bc0116830101000015e902000bfb28cb09861b94d69be8d710a680c3f2810bd280b0bf9307b497c1e2af05b7aaebfbab02bc87eba0e501bdd1c0ada363aad8c8bd2d93b3f2b31b8bd2ab850983f0e3d708c8ffaac553000601e501edd58e9704000601e50192cc9887499182eb219f81a513f980e30ab9a4fd14000501e501d595b179c9976bf6f123fcfb1ec99515cafd12000701e501a2d102000501e5013be71ebf220bfb07001a01e501e80102000001180f0102062b350d02040203010e00000005020314041302180376011918030c0a1028000a01c0010c8728d709861baff69fb0d310b6adacb6e50bddd79fddff07bbcee5d38b05bce4b9bcf702bec4f79bd901bf8fe190cf648eace4912dc0da969f1ba6e9a6f9098cf8b7d308d1cbf4b906e880f1ff02f0c3fc9302a2d5d0d50193dfa1c349dab2b721c0ae99148d828f0ac3e2d105a4bbd302d7ebd57ac3936ce39524a1871ec99515e0d10ca0e5068ed103a5f501d5b96fe73ca31ebf220c870a9509c10983038101e701a5694d372321150f0b070503011315c1010101b600250101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block36 (.nil))
      26 3367 0x11030a181818181705070d0a030a010f0009039e011aad020004000601d80118e8f5f4d1830ef293c5fdb50ad1c4e8ebef12000c01c60103c5eca2f9a506000601c0010290a7aec8e306000601ba017be3acb8ad05000501b50139e1c7f89505006501b0012701001b01b0011aac010d9d024abae1ddf3890af727c7098606e2b7b78abb04fbb197a9e702a0e7e7d8e901ada4d7e8bf5ae2ba98a129a18ee88f18e0d5d88908a09cc88307eab4fdc907a9d8cfa502ce91d4c302b8c89ab701c8bde5f57cc9a2c942e9f7a71eb093a9129cf1ff08f78bdd04abb9cf02b7e0a56f8bc367f5b720eff71ec99513dce10182000601f00102fec503000501f00136d31ebf200af707001901f0010d9601040000741c05132d030c0b010a0e020c05050110000019000806cf01f5020003000601d80118ffd0ccf7d50effe3c7e1b30adba2c5c5c912000c01c60103c98bc1ecc306000601c0010292a0c18df506000601ba017cd4cc91fb05000501b5013a96b4ccd305006501b001270b8103001a03b901f4010cff024afef1e6e6ff0b8127d1098606e8d094fddd04fff6c2cb9102a2f086ff9f01aec39de5f95bb5c0afa729c6eedba918f7a8e9ff08a7e2f8d507f1ca90bf07b0b2c6c302d0c3b09502bae697c101c9f59cf37cc9a2c943a789d11ecbf8df12adc8b908ffa1cb04afb5e902b9fdc36ff19568d4c1218e811ec99513eee70181000702890181a3020006028901851ebf200b8106001a03b301fa01000516c70106028e01199fb5fbe0fb0f92ed9786fd0ae8f2c7a9c706f1a5feebf318000601f60103cdd0ed8ded06000601f0010294fda7eedb06000601ea017df3928fb505000501e5013ae0b38fdd05001901e0010503cc010a01db010506d1010501d60101bee0ddc905000613a20191d4a7870188a0c2eb7cc9a2c95cd8c7b356dac1e74fa2fedd43fcd6bf3fcaf4c33a91909130c6e2ad29003501aa01330b8f03001a039b01a9010cd5024bdea1f3a2f10b8f27df09860586a4b2acff02a5e1ffced101b0a199af975ca9e2cfc929fbdbafe7199783cff108b2abeffb07fbce91b107b9e3d3ed02d3efb0bb02bdf6c6cf01cbf683bd50000501f101caf4c31ef2ed9111abd9fb098ad9e504b4fda702bd8ced70ffbb69d9cf21b88f1ec99514888926000701f101858d02000601f101cb1ebf1f0b8f06001a039b01d40103000011051a13050e0a440407050a0212000909cf011995020004000601dd0119a8c0d2a3cf0f98a6e4c8c90aece4ecb3eb06f3e38ae6e718000601c50103cef6f9bbf906000601bf010295e0fc8aaf06000601b9017ea0b8b3a105000501b4013af5c4fea905001901af01050385014c01aa01280b9303001a038f0194010ccd024bf9c1f6eaed0b9327e3098605888cf6edc302a6cbd8f7cd01b0e0cefafb5ccafed8e52a8ae8918b19a08ba3ed08b5aeb6cf07febcffad07bcbae9f902d4e9d58f02bee8f8d301ccbfb38950000501e501e1e4f71efdfc8d11b1f8cf098dfc9104b6c8cb02bdfef971a88f69ffd321c4931ec995148fa526000801e5019901000601e501df1ebf1f0b9306001a038f01ca0100051685018b020003000601e70119ad85fdc4f90f9b83cba9af0aeeddfef8fd06f581d0e4a118000601cf0103cfc9ffd2ff06000601c901029692e6989906000601c3017eb78bc59705000501be013b808df5cf05001901b90106e880f104000b01b40102a2d5d004000601af0101bfc7d7b305003d01aa012a01001b01aa01198a010cc7024c8791f8ceeb0b9527e50986058981998de502a780c5cc8b01b180a9e0ed5cdbccddb32a92aec1dd19a4cf8deb08b6efd9f907fff4b6ab07bde6b4ff02d5a6e7b902bfa291d501cce48aef7cc9a2c93fed9d911f83c3cb11b587f9098fcda704b7ae9d02beb7ff71bcb96a92d521ca951ec9951492f37c000701fb0186df02000601fb01e91ebf1f0b9506001a03a501c501040000151505102101130407080a18031613000803a50118f7020004000601e70119b690d487cd0fa0bd98eafb0af2d0a483a106f7bedcdf9518000601cf0103d0f08c818b06000601c9010296f6bab3ed06000601c3017ee4b1e98305000501be013b959fe49b05001901b9010503a4010a01b4010509ac010501af0101c08ca8cf05003d01aa012a0b9903001a039a01f6010cbd024ca2b1fc96e70b9927e90986058ae9ddcea902a7ea9ef58701b1bfdfacd15cfce8e6cf2aa1bba38119add6e1e708b9f2a0cd0882e3a4a707c0bdcb8b02d6a18c8d02c094c3d901cdadbabb50000501f001848dc51f8ed2c711bba6cd0992efd304b8f9c102bfaa8b71e58d6ab8d921d6991ec995149a8f26000701f00187eb02000501f00137fd1ebf1f0b9907001a039a01bb010400001a0225130a0222021503180216010e14000a0fcf010601dd0119c3e0d5ebcb0fa8d3cd8dad0af8bbdbd2d706fb9aaed7c318000601c50103d2e99ec69d06000601bf0102988bf8ddab06000601b9017fa8ab9ee505000501b4013bb4faca8d05001901af01050688014c01aa01280b9f03001a02fe01d9010caf024ccba281c2e10b9f27ef0986058dc6c4af8f02a988e4f2c101b29eefdea75daed2f4b92ab88eb4f719bba29fe108beb68acb088789c9a107c4c0ac9d02d7d8c38b02c1c08edf01ce9bc1ed50000501d401a6b6931f9fa98111c4d4cb0997e39504bbaab702c0d59d72a28b6af1df21e89f1ec99514a4f926000701d40189bd02000601d4019b1ebf1f0b9f06001a02fe01ac0100050fc4010601d90119d5f682f0f30fb3c6e890c50b80a0a5e79f078094c6cdab18000601c10103d5b5b7a2b506000601bb010299d3a194d306000601b501018082f7e6bd06000501af013bdf9ea7a505006501aa01270ba703001a03b301b3010c9f024d81e288d2d90ba727f70986059197cdb09702aadc97c4b901b39ddaf5ef5df18b86f12ad6a7f7bf19cdb1c7d908c4bb97f3088ce7a59907c9eed8b502d9cd8cb302c3a4f2e701cfaea18550000503ad01d496fb1fb5c6f911d191f3099ea7ed04bec0ff02c2b9b572f3b36bbde72280a71ec99514b3b12600070289018bd5020006028901c31ebf1f0ba706001a03ad0199010300000107008118a102000d000602870119df80d9b3c70fb980b5d2910b8492caf1c30782d1d2c89f05938091f0db03d6dbc3d0c124000601e301029ab6f5b0a706000601dd010180b09e8aa906000501d7013bf4b095f105001901d2010503a6010a01cd010503a6010501c80101c2c1968d05000703a601c39583018af7d8f77cc9a2c95ec281df58b4f2e34fa2fedd45a7f09b1c003901a401310bab03001a039101a0010c91024d9d828c9ad50bab27fb098602abc5f0edb501b3dd90c1d35e92a7908d2ae5b4d8e319d6b99bd508c7bddec7088fd6939507ccc5eec102dac7b18702c497a4eb01cff7d0d14a000501ed01eb87af1fc0d5f511d7b0c709a1ca9904c08ca302c3abc1739c876be3eb228cab1ec99514bacd26000701ed018ce102000601ed01d71ebf1e0bab06001a03910190010400000006000601f20119e3c684d4f10fbbdd9cb2f70b868bddb6d50783f098c5d90593f4b490fd03d7aec9e7c724000601ce01029ae8dfbe9106000601c8010180c6f19c9f06000501c2013bfef98d9705001901bd010506a2010a01b80102a2d5d0d505000501b30101c2e3bedb01aeb3b0b30194ddaf950f003d01a4012c01001b01a4011897010c8d024daad28dfed30bad27fd098602abfaddc1f301b3fceba7c55ea2f594db2aecfb89b519dafd85d308c8ff81f108918dca9307cdf1b9c702db84c3b102c4d0bded01d09ca8b77cc9a2c940f6bfc91fc69db311dabff109a39baf04c0f1f502c3e4c773b0b16bf6ed2292ad1ec99514be9b76000701d7018da702000601d701e11ebf1e0bad06001901d7010c8b0103000017fd02000a000601d90119f19686b8ef0fc3f3d0d5a90b8bf795868b0787cbeabe870596d19af1e303d9a7dcacd924000601b501029bfe9de7cf06000601af0101818aead28106000501a9013c9ed3f38905006501a401270bb303001a039301fc010c87024dd3c293aacd0bb32883098602ad99a3bfad01b4dbfbd99b5ed4dfa2c52b83ce9bab19e8c8c3cd08cdc2ebef0895b3ef8d07d1f49ad902dcbbfaaf02c5fc88f301d18aafe94a000501ef0198e8971fd6f3ed11e3edef09a88ef104c3a2eb02c58fd973edaf6caff322a4b31ec99514c98526000701ef018ef902000501ef0138ff1ebf1e0bb307001a038d01fe0104000019260f1206130203062a0f0a0c12000a02fe010601de011a8cb68a80eb0fd4a0b99a8d0b97ce84a4f7078f838eaee3059c8ae8b3af03dd9a81b6fd02afd6afbaa1029ea99abacb30000601ae01018292ddbdc506000501a8013cde89beed05001901a30106e880f1ff05004c019e012801001b019e0117c9010be7024ea5a29e82c10bbf288f098601b69a9cbcc75fb8b3be992bb0f4bf971a83dfbfc108d6cabfeb089e80b98107d9f9dcfd02dfaae8ab02c8d39eff01d2e6becd7cc9a2c941ddb9b31ff8a0e111f6c9eb09b1f5f504c884d702c7e5fd74e7ab6da1ff22c8bf1ec99514ded90ca0e5068ed103929d01d5b96fe739bb1ebf1d0bbf0a9509c10983038101e701a5694d372321150f0b07050301130be4010301a2002b0101000100
      (by decide) ⟨699, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,2,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 267 0x118502182c0f0d150220110c010b010c0511831300054901f5020218070a0e301701170e010403010201101300051801e90100053101d30236061644050f020106030a0502000010c1020f21172f010117180103030a04050e0510bf2600052301b90100052301b502110619110402011118071813030204100401120510b31800052701b30100050601ad0100052101ab020206020301021841085b19042e26030a100510a91600051f019f0100051f0191020317012a62150205070d041814050e05108f0203000010890201000010832000051e01ed02150e050823010414100601192502090110050200000feb1900050601db0100050601d9020100000fc102010900430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block38 (.nil))
      35 238 0x138b020f021c042c042311160a0c010c0513890203000013831900050601ff0100050601cd0100051d01c502161a06122901062d01050f070c0512c30203000012c11800051a01af0214011d2e0420181312010a010c05020000129915000506010501830112830200050601f50100053501eb0234050d211b0f090414010a0511e91000053b01e1020e0513222a040101141b010d040103010201120502000011d71b00050601b90100051b01af02042817060f120f08050f0a0511ad1000052101a90201000011a7021b08010c34110c02011813050f020602100511a502030000119502012400450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block39 (.nil))
      36 262 0x15c702080a2014340e051d020b010601020101100502000015b31a00050601a7020100001595020707182c045c0d0d020e091120010e0515931a00051501fd0206030d27161a1701260b0a0514fb1000051701f1020c1f1a030d2301120d1102170c0514ef1200051f01db027602181818140301110713050501060603020101140514d70203000014cf2000050601a901000506019f01000506018f0201000014890700053801ff0218183f09140314050301060704040e0513fd1400051901f1021b0411022e0718180806030403010e0513ef0203000013eb1a00051c01dd0202092718130302320505010402060e0502000013c502010000139902011f00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block40 (.nil))
      36 323 0x19af02010000199b02070308052d040e060c0f011107250507100519950203000019912300053a01fd0204051816030272160418020426070e0518f71400051b01df021003010402271d1704191206020c0308100518db1600051f01b90100051f01a702041e3012060f071a0804090102010e0518a502030000189d0201000018832000052101cf021d05021501021701270913051a070e02100517cb1600054501a502010000179d0213010423010e2e080e1c15040c05179b023d251801012b0a1003010a05179902050000178d021a021530330f08010c01010801020e0517890203000017854600050601f50201000016df020d0215010218141b0c0d18040d080e0516dd0203000016b3020c03200b0f18180410011d0b0503030110050200001689021a280f0201161a320b0506010c0502000015ed02014e00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,true⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block37 (.nil))
      20 2623 0x2085020004000601e201178ef5d891a306000601dc0109f48deef58f06000c01d60103a6d9faa78506000701d001fdcfc9b18305000601ca0173a495dc8d05000501c50135e69b99f505001901c00105069c010a01bb0105139c014201b6012901001b01b60120840110850245ace188b3e90a9726e709860defad81d79506a6fd9884db04cfe4ab9d87028cff8881c901a1b2d1cddf54c598bb8126b6dcc9af17879df8e907d7dfa8a307a5d0aea906e9acbd8502b79ae4e302a38ee9d701badcefd554f0849b3a9cc8ab1ca5ac890ff0c2a308a8d3bd0485aaef02a2ae8567bbe360e4d71ecf971ec99512afc108acef068feb02e4a501d5e368cb32f31cc3210a97019d001901d30110820200051ad3010601d801179880aed3f706000601d20109f88093ffb306000c01cc0103a88086d59106000701c601feb39dccd705000601c00173d1bbfff905000501bb0135fbad88c105006501b6012701001b01b6011fdd010ff70245c8818bfbe50a9b26eb09860df4e6cf98e106a9baa3ffcf04d1ccefddcb028de8e1aac501a1f28799c354e6b4c49d26c5e9aad31790a5cce507dae1eef707a8bf9ca506ec83d39102b89589b702a4819bdb01bba69fa15591b18f3ab3b8df1cb0bb850ff6e0f708abf5e90486f69302a3a09167e4b7618adb1edb9b1ec99512b6dd08b093068ed102e5b10191000601d801871cc3210a9b06001a038901ee010300000006000601dd0117b3a0b29bf306000601d7010a83d7839e9f06000c01d10103abf2abdfb506000601cb010280de9a9fd306000601c50174d9aeebbd05000501c00136bae2d4a505001401bb0106f48995b505000509eb014c01b101280aa703001a03b101ed010fbb024699e196d3d90aa726f709860e8593b7ddc506b0f1c7f0ab04d786bd9f970290a5eda5b901a3b0a7fcef55ca88dff126f38fcebf17abbcc8d907e3e9c2f307b18be69902bb83f7b302a6d8b1e701bd82ae8557000502800180e4d71cd1e7f91197beaf08b5dced048bd7ff02a5f6b568deb361fce71effa71ec99512ccb1260007028001e8d5020006028001c31cc3200aa706001a03b101b601000509f001174402020d540211052a14060c06060401120000001107030f071a1502010a0b0318180306060a1228000a0399010601d30117b7e5ddbd9d06000601cd010a85d095e3b106000c01c70103acc5b1f6bb06000601c10102819084adbd06000601bb0174f081fdb305000501b60136c5abcbcb05006001b101260aa903001a039901db010fb50246a7b198b7d70aa926f909860e87f09ebeab06b2908dede504d7fadfbfb90290dad9f9f701a3d082e2e155dad6e4bf26fad5ff9117b080b2d707e5aae69d07b2c39d9702bbc189dd02a791cae901bda785eb57000501e8018d81f91cd7afb7119ae9a108b7ae83048cbdd102a6afbb68f2dd628fe91f85a91ec99512cfff26000701e801e99b02000601e801cd1cc3200aa906001a039901ad010300001004060202390d0114051825030404011016000a0397010601d30117c5b5dfa19b06000601cd010a8bbbcdb2e706000c01c70103aebec4bbcd06000601c1010282a5c2d6fb06000601bb0175b3fbb39505000501b60136e586b1bd05006001b1012601001b01b1011ea7010f9d0246d0a19de3d10aaf26ff09860e9086d2e0dd06b5ebdfe69304dad7c6a09f0291f99ff7b101a4af9394b7568cc0f2a92791a9918717bdcbf0d107e9eed09b07b6e9c29102bcf8c0db02a8bd95ef01be958d9d7cc9a2c93fb1d9df1ce885f111a4e9f708bca1c5048eeec702a7dacd69afdb62c8ef1f97af1ec99512dae90183000705a601eaed01d5b968cb33eb1cc3200aaf0e001901f0010f9301030000201c181809020c010e041e0d010b0e15000a07a1010601dd011892d0bed7e506000601d7010aacc788ca9906000c01d10103b9c2adc3b306000601cb010288f4cec28506000601c50178b580e3eb05000501c0013898de9dc305001901bb01050395014c01b6012801001b01b6011c9f010e930248b7f1bc87af0ad127a109860ebeb0a5cea306caf385baed04ea908cc4e10298fbd793cf01a8ca9ad8c958a6efc0d72891d5cbf9188accfaaf0883c4a8e507cf97e8ef07909cbdb302c587f8a502b089bf9101c384e1e35d000503c30181cba11dc6c58f11ddc38908d885bb049caeb902afa4b36c89a5658c911ffdd11ec9951398970ca0e506b2dd02f49301dfa56fe735951cc3210ad13b00190280010e8f01030000010700811bf702000e0006028b0118a0a0c0bbe30600060285010ab2b2c099cf06000c01ff0103bbbbc088c506000601f901028a8a8cebc306000601f30178f8fa99cd05000501ee0138b8b983b505001901e901050794010a01e401050794010501df0101b79fecc10500060794018bf6cb8f0182f296d309000507940185d2db53a5dfef07003901c3012f0ad703001a03e801f601010406130c02021c0101200d03010e0548e0e1c1b3a90ad727a709860ec6c6d9f0d506ceced7b39b04ececf3a5c7029a9a9d918901a9a9ab8a9f58d8d9cec128a8a8ddef189898b8a908888892e307d3be8de907949f9ec502c6bfafa302b1b58a9701c3f2e99569000502a501a6a3871dd79bc911e7c3df08dcf8fd049edfaf02b0cfc56cc6a365c597208fd71ec99513a38126000702a501f5e502000602a501b31cc3210ad706001a03d501fb010400001a04020202080d01012e03151b16040b01060418000532011a070e08030101182b051808100309080104121300071c01060103160b0a02030e0602026a0e300e020602011415000c06c5010601d80118adf0c29fe10ecedd8e93870ab89df7e98512000c01c60103bdb4d2cdd706000601c001028b9fcb958106000601ba0179bcf3cfaf05000501b50138d893e9a705006501b001270add03001a03a801cd010df1024989d1c6dfa30add27ad098606d2aaa9abc904efc9da86ad029bb8e38ec301aa88bbbbf5598ac3dcab28befbefe518a5e3f6a3088ccbfce107d7e4b2e30798a1ffd702c7f6e6a102b2e0d59d01c4e0f0c756000503b901cafaed1de7f28311f1c4b508e1ecbf04a190a502b1fad76d83a165fe9d20a1dd1ec99513adeb26000701f801f7b702000601f801d11cc3200add06001a03b901e6010300001b9b0200090006028b0118c085efa5890ed9d0a9969f0ac082c1fdcd12000c01f90103c080eba9ef06000601f301028ce6f3cca906000601ed017a97c0978705000501e8013982b7c6bf05001901e30106e880f1ff05000a01de0102a2d5d0d505000501d90101b99088e301aeb3b0b3018dae828d01849de1d97cc9a2c959faaff11c003901c1012e01001b01c1011b9a010d0401160907100e01061901010a04010101120549c091cdef9b0ae527b5098606d7a4c1a1b104f39ae387b5029d8c95e0bb01ab87a6d3bd59ccfbeee328dd95b2ad18b7f39e9b0892d18a8907ddc28edb079dd0abef02c9ebafc902b4c5b9a501c5f3cfdf7cc9a2c941fbeff51dfe8ffb11feeffd08e8b19704a4a6ed02b3deef6dd4c966caa520b9e51ec99513bca30ca0e5068ed102f9cf01d5b96fe735f91cc3200ae50a9509c10983038101e701a5694d372321150f0b07050301130dcd010401c500230101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1301,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 326 0x118702130d0c05072f153d0105020403010e0511831500055e01f50204311f0a040101011714050306080701100502000010e91900054601d5022f010c0518071701171d100301010e0510d3021308040b3d12052f03090a060c0504000010c1021425060405145820121c06050f010e0510bf3b00052301bb0100052301b502160901041004110e11160101280503021601120510b31800052101b30100050601ad0100051b01ab0230160315033a110c09010a0510a91000051d019f0100051d0191020107340e021f0c0c011818010c05108f0203000010890201000010831e00055001ef02641004181815030b0d1602171202050110050fed020f060308040c041503181502012c0d0d010212050400000fed023b0d17010b2518120501060e0201010110050feb020300000fdb4b00050601d9020100000fc102010900430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1301,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block43 (.nil))
      35 244 0x138b020e0e14043f17150d03070e010c0513890203000013831900050601ff0100050601cd0100051f01c7020418142608030304220e050d02010e0512c30203000012c31a00051c01af02170104080a2c06160133070e01010e05020000129917000506010501850112830200050601f50100053701eb02111f15130e0b06300104080507010e0511e91400053d01e102190412160b181105310a030504020101100502000011d71900050601b90100051f01b1020c08033211031a020e0a18090f010e0511ad1400051d01a90201000011a70207020c5602111d02011206010c0511a502030000119502012000450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1301,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block44 (.nil))
      36 283 0x15c70214010a023028230601020504030111000501f20115b30200050601a702010000159502010b0d1502010c210201181802080e01100515931c00051c01fd02018b050b0d290601180710010210020302100514fb1700051901f1020f05080e0e0820183802080702060e0514ef1400051901db020c021807102e02011503210c03010e0514d70203000014cf1a00050601a901000506019f01000506018f01000506018b0201000014810213050b25150201110303011c050a0501100513fd1c00051701f10206021e0c0c3d0b0c0e1204010c0513ef1200051701ed02670e010829190c1a0a2f01010c0513eb0203000013dd023b050212310b04440207070304020e0502000013c702010000139902013600470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1301,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block45 (.nil))
      36 348 0x19b102010000199b0208041e1830111a0401020703040101050101120519950203000019912500053601fd022a210302121706171a02070807010e0518f71400051701df021e14180809073904070201020c0518db1200051d01b90100051d01a702712e020f09071618011910090c0518a502030000189f0201000018831e00052301cf020c060303081016020a0c026b251d09020603120517cb1800054d01a502010000179d020c0215030710012f14030218020b03091005179b0212020b230e2906100107011809010e011005179902050000178d02074210160c0b0201210708010c0517890203000017854e00050601f70201000016df021a1105430205070e010218020a040801100516dd0203000016b3022907153201070c041c060703050131000516011689021c0b0d1701040a061c2f010306100e0502000015ef020b1b36040a0e14080a0205040c0515ed02032b00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block42 (.cons rankEight1155Head1217component_11Block41 (.nil)))
      23 1414 0x208f02000a9726e7098601eaacc3ad839d4e8eebe4abdf4a91b9e6e6dd45ace188b3e918db93a2a29f178ef5d891a30ee9f1fafaf906ded6dae6b704cfe4ab9d87029fc7c8f7bd01a1b2d1cddf54c598bb81298a9cda9b17879df8e9089bd2c59f07d7dfa8a302b79ae4e36b000601d401badcefd554f0849b08000501d401a5ac8903000501d401a8d3bd0485aaef02a2ae8567bbe360e4d71ecf971ec99512afc108acef068feb02e4a501d5e368cb32f31cc3260a972f001901d401208e010200001fe702000a9b26eb098601eb88ce95bec94eadc4dcbfc34aaecacac48945c8818bfbe518e4ee98ec83179880aed3f70eefdbdbdab506e1a9d89dbb04d1ccefddcb02a0b8c889e901a1f28799c354e6b4c49d299aaeef8f1790a5cce5089eefe38307dae1eef702b89589b771000601ce01bba69fa15591b18f3e92dda51cb0bb8510f9bcad08abf5e90486f69302a3a09167e4b7618adb1edb9b1ec99512b6dd08b093068ed102e5b138000601ce01871cc3260a9b06001901ce011fe602000501ce01f702000aa726f7098601ed9ceecef0cd4f89cfc4faef4b85fcf5dc8d1981fefcc9af17b3a0b29bf30f8198fdf8e92e000701ce0180b2ffa8a302a38bc5c0ed01aed3dcf3db55ca88dff129cae5adeb17abbcc8d908a8c7bcaf07e3e9c2f302bb83f7b32f000701ce0182ae857ea5f0e33f80e4d71cd1e7f91197beaf13000501ce018bd7ff03000501ce01deb367a7b91effa71ec99512ccb10e000701ce01e8d502000601ce01c31cc3250aa706001a01ce01f601000501ce01e502000aa926f9098601edcaf4838ea34f98fc8184e14b94c5a7cae31986ecb7eea117b7e5ddbd9d0f848deea8c72e000701ce0181afa4e2ed02a3c4858a8301aef5cfecb555dad6e4bf29d2eeb8a517b080b2d708aa968ba107e5aae69d02bbc189dd2f000601ce01bda785eb7ebeb2ad3f8d81f91cd7afb7119ae9a114000501ce018cbdd102b5f6ab68f2dd67a7b91f85a91ec99512cfff16000701ce01e99b02000601ce01cd1cc3250aa906001a01ce01e4010200001eb102000aaf26ff098601eed5849fe7a54fc781b5a2b74bc09ebd96e51995b4e9dcf717c5b5dfa19b0f8cecbfb7e134000701d10184a49592cb02a4edc3e5c501afdba8d6c3568cc0f2a929eb89d7d317bdcbf0d108af81f7f707e9eed09b02bcf8c0db2f000601d101be958d9d7f87f78b3fb1d9df1ce885f111a4e9f714000501d1018eeec702b5f6ab69afdb67a7b91f97af1ec99512dae916000703a801eaed01d5b968cb33eb1cc3250aaf0e001901d1011eb001020000000ad127a1098601f4e3e097dfdb51cbf5b2cac94db7ed8cf09b48b7f1bc87af19e7f9d9d0891892d0bed7e50fbeafb5e39f38000701d70194e591f6b502acadfcc1bb01b49bcadabd58a6efc0d72af4a489ad188accfaaf08cabab5890883c4a8e502c587f8a52f000601d701c384e1e304000501d70181cba11dc6c58f11ddc3890b000501d7019caeb902b5f6ab6c89a567a7b91ffdd11ec9951398970ca0e506b2dd02f49301dfa56fe735951cc3260ad12b001901d7011ca702000501d701fd02010000000add27ad098601f6f880d191df52a8809b85f54e8f9fb8889f4989d1c6dfa31a858abdadb518adf0c29fe10fcfecd881d309f294dcaffd059acef2d5f102af80f9f8bf01b5e6fcaed9598ac3dcab2ba4dac88918a5e3f6a308d4928eb5088ccbfce102c7f6e6a102b6ddd2b901c4e0f0c77cc9a2c941cafaed1de7f28311f1c4b508f0b1f304a190a502b5f6ab6d83a167a7b920a1dd1ec99513adeb0ca0e5068ed102f7b701d5b96fe735d11cc3260add0a9509c10983038101e701a5694d372321150f0b07050301131bd5010100001ba1020100001ab30215051a11051a3e0a0d0506010c051aad0203000019fb02090b020d2419180e061e020a0a010e0519f70203028a002b0101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block47 (.cons rankEight1155Head1217component_11Block46 (.nil)))
      23 1949 0xa9726e7098601db9be3d9dea94989a19df4e345ace188b3e940efcff0acc5178ef5d891a315cfeffae4970defad81d79506a6fd9884db04cfe4ab9d87028cff8881c901a1b2d1cddf4f8ac1d6fd26b6dcc9af15c8d7ddc507d7dfa8a307a5d0aea902b79ae4e302a38ee9d701badcefd572000501ce019cc8ab1ca5ac890ff0c2a308a8d3bd0485aaef02a2ae8567bbe360e4d71ecf971ec99512afc108acef068feb02e4a501d5e368cb32f31cc3260a973b001901ce01208f010100001fe902000a9b26eb098601dbf1f5bf8ca549a5fcbfd9b745c8818bfbe5179880aed3f715d8afc8bc9b0df4e6cf98e135000706c201d1ccefddcb028de8e1aac501a1f28799c34fa9cb9ba926c5e9aad315d194c1d107dae1eef707a8bf9ca502b89589b702a4819bdb01bba69fa174c3e0a53ab3b8df1cb0bb850ff6e0f708abf5e90486f69302a3a09167e4b7618adb1edb9b1ec99512b6dd08b093068ed102e5b16d000601ce01871cc3250a9b06001901ce011fe802000501ce01f902000aa726f7098601ddf4aaef969949fc8ea587b34699e196d3d917b3a0b29bf315f1eeb1c4a70e8593b7ddc509b0e6959da304d786bd9f970290a5eda5b901a3b0a7fcef55ca88dff126f38fcebf17abbcc8d907e3e9c2f307b18be69902bb83f7b302a6d8b1e701bd82ae856e000501d50180e4d71cd1e7f91197beaf08b5dced048bd7ff02a5f6b568deb361fce71effa71ec99512ccb126000701d501e8d502000601d501c31cc3250aa706001a01d501f8010200001ee702000aa926f9098602f2b4abcde0d101de9fb3e1ed974a8abbf5f9dd46a7b198b7d717b7e5ddbd9d15f68e98b0a90e87f09ebeab09b2cf9cdded04d7fadfbfb90290dad9f9f701a3d082e2e155dad6e4bf26fad5ff9117b080b2d707e5aae69d07b2c39d9702bbc189dd02a791cae901bda785eb7b000501cb018d81f91cd7afb7119ae9a108b7ae83048cbdd102a6afbb68f2dd628fe91f85a91ec99512cfff26000701cb01e99b02000601cb01cd1cc3260aa906001a01cb01e601020000000aaf26ff098601dfa0ceb9f2914ab5c4e8d0db46d0a19de3d117c5b5dfa19b1682edccf4af0e9086d2e0dd09b88ab39fcb04dad7c6a09f0291f99ff7b101a4af9394b7568cc0f2a92791a9918717bdcbf0d107e9eed09b07b6e9c29102bcf8c0db02a8bd95ef01be958d9d7cc9a2c93fb1d9df1ce885f111a4e9f708bca1c5048eeec702a7dacd69afdb62c8ef1f97af1ec99512dae9019c000703a801eaed01d5b968cb33eb1cc3250aaf0e001901d4011eb1010100001ca902000ad127a1098601e4fce5d7b8ef4ca9ccc7e8a548b7f1bc87af43e19ee3e1f31892d0bed7e516cb8aa1a0d10ebeb0a5cea33b000701d401ea908cc4e10298fbd793cf01a8ca9ad8c952cd8bf5fb2891d5cbf916c3c988f30883c4a8e507cf97e8ef02c587f8a502b089bf9101c384e1e339000501d40181cba11dc6c58f11ddc38908d885bb049caeb902afa4b36c89a5658c911ffdd11ec9951398970ca0e506b2dd02f49301dfa56fe735951cc3260ad13b001901d4011ca802000501d401ff02000ad727a7098601e5fe80afbde94cd4d5babfa348e0e1c1b3a94487bd81ae8518a0a0c0bbe316d7e9d5e4d70ec6c6d9f0d534000701d401ececf3a5c7029a9a9d918901a9a9ab8a9f52fbda9cbd28a8a8ddef16d0a49f8508888892e307d3be8de902c6bfafa302b1b58a9701c3f2e99539000501d401a6a3871dd79bc911e7c3df08dcf8fd049edfaf02b0cfc56cc6a365c597208fd71ec99513a38126000701d401f5e502000601d401b31cc3260ad706001a01d401fe01000501d401d702000add27ad098601e6ff9b87c2e34cffdead96a14989d1c6dfa344addb9efa9718adf0c29fe116e4c98aa8dd0ecedd8e938734000701d401efc9da86ad029bb8e38ec301aa88bbbbf553aaa8c2ff28befbefe516dcffb597088ccbfce107d7e4b2e302c7f6e6a102b2e0d59d01c4e0f0c739000501d401cafaed1de7f28311f1c4b508e1ecbf04a190a502b1fad76d83a165fe9d20a1dd1ec99513adeb26000701d401f7b702000601d401d11cc3260add06001a01d401d6010200001ba302000ae527b5098601e8abbed29edb4db994f0dfc949c091cdef9b44e0d8f18aaf18c085efa58916f5c8a5d8e50ed9d0a9969f09a0b4d1d88904f39ae387b5029d8c95e0bb01ab87a6d3bd53e8bbcbd728dd95b2ad16edf8fdaf0892d18a8907ddc28edb02c9ebafc902b4c5b9a501c5f3cfdf7cc9a2c941fbeff51dfe8ffb11feeffd08e8b19704a4a6ed02b3deef6dd4c966caa520b9e51ec99513bca301a5000701cf01f9cf02000501cf0135f91cc3260ae507001901cf011ba2010200001ab502000af727c7098601ebaf8edaadc94ebaafc8e4c34abae1ddf38918e8f5f4d183179be6c3a4f70ef293c5fdb509f9d0c1b4b304fbb197a9e702a0e7e7d8e901ada4d7e8bf5ae2ba98a129a18ee88f18e0d5d88908a09cc88307eab4fdc902ce91d4c302b8c89ab701c8bde5f50185faaff342e9f7a71eb093a9129cf1ff09c5fee104f8e58702b7e0a56f8bc367f5b720eff71ec99513dce10ca0e5068ed102fec501d5b96fe736d31ebf250af70a9509c10983038101e701a5694d372321150f0b07050301131ab40102000019fb020c0d0f0a0c0c0a29040906030c0519f7020301ea002b0101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,1,true⟩],1847,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2331 0x51694010eb72b83098613cce8ffb4f108f4afdce9bf06c4a2ffe6fb02fc8ff4a39501e489c5e1f377bbedd7ed36a6ec858320cac0e9b50aee95cde70aa7acb0f509d5fbf9e503b7e490a7039cd3fdf701bcbd99a370c5b9cf3af9db9159000501b20189f5f903000d01b201929ba760abd12bb3b71ebd9112ccf30ca0e50699d102e2d301d8b91b000801b201b701001a01b201db0100050e8b010ec52b91098613dfeb8de9b308fd8291f5dd06caceafa39102ff80dba79f01e5e6e9fdf978afe297a736dbc3f3a920ea8f91ff0af8dab0d50ab1acb8bf09dfad878f03bb8ee895039fe4ad8501bdf4888971b2d28d3bb2f49359000501e20199c2cb03000e01e201a99560abd12bddc51ebd9112def90e000b01e2018b01000801e201c501001a01e201c9010100001b04032d024b13051101010203010e0000001f040a0f17011b10030101170129010102020101142c000a0fa1010ecb2b97098613e7fea6a4bd0980dca8d6b306cdaa8ce1bf03809ee2f29101e6c5d4f7d778e1b8d78936f28e90a720f7d5a3b10afd9cb6bb0ab5d184f109e3afe8a103bcc5d6fb03a18ff88b01bec2b7c771e1b8833bcbb558000602db01a09aa503000d01af0193e5fb60abd12befcb1ebd9112e6d70f000a01af01da0100070f8f01210ecb03001a01af01c101000502db01bd02000ecf2b9b0986098398b7ec9706cf91f5e0b303818892cedd01e784f1c8eb7982c7d6f5378194f8fb2180d9aefd0b809de4ff0ab8bee2bd09e686fead03bdbfcbbf03a282aa8f01bef6d79b7280d1a73bdbe1b956000501ac01a4d4e103000e01ac018ebf60abd12bfbcf1ebd9112ebeb0e000b01ac01a101000801ac01cf01001a01ac01bc01000605c101d12b9d09860984b6bfb78906d085ea9fed0381bceabd8301e7a4bff1b579938f96eb3788d8ada521859bb4e30b81debca10ab9f5d1a309e7b2c9b303bdfcc5e103a2bbc39101bf90e78572909df94e000901af01a6f1ff03000e01af01a2e160abd12c81d11ebd9112eeb50e000b01af01bf01000801af01d101001a01af01b901000505c101b502000ed52ba109860986f2cecced06d1edd39ee10382a69a99cf01e7e3dcc2c979b49e96d73797df95f9218e9fc0af0b84dfeae50abce3aeef09ea89dfbf03bef6baa503a3adf59501bfc586d972afb79d52000901b301abacbb03000e01b301cba560abd12c8dd51ebd9112f3c90e000a01b301dbfb02000801b301d501001a01b301b401000901b301b302000ed72ba30986098890d697df06d2e1c7de9b0382daf287f501e883aaeb9379c4e5d6cd379fa2caa32192e1c6950b86a0c2870abe9a9dd509ebb5aac503bfb3b4c703a3e78e9701bfdf96c372bf83ef52000901b301adc9d903000d01b30194dfc760abd12c93d71ebd9112f6930f000a01b301dc9902000801b301d701001a01b301b20100080c8d0110a702000ee12bad0986098ea6fc8e9906d7a58e9bbd0384e2a9afb301e9a1b2b6857a97cb969b37c4f3cff521a9abe3930b8de3f6b10ac5acc7d309f28fa1e303c1e497f103a6858ba101c0e1e5d5738d838953000901ac01b8dbef03000d01ac0195c4f160abd12cb1e11ebd911383850f000a01ac01ddaf02000801ac01e101001a01ac01a601000602db01ed2bb909860995dba9cfc506dcdcc9989903879eb8c59701eadf88a9c17afaf895df37f28889f121c4b885f70b96e881fd0acdf5e0b709fa94e48703c4d1f5bd03a8dca1ad01c1fec4d173eacef54e000901af01c68ba303000e01af01bebd60abd12cd5ed1ebd911392c10e000a01af01dee302000801af01ed01001a01af019701010000109102000ef32bbf09860999b5c0b09b06dfb8a6d6c70388bcc0908901ebbdf3a39f7bacced5c13888d2a6ef21d1fe97a90b9baa87e30ad29aace909fe97c59903c688e4a303aa87ecb301c2ccf48f7499b4eb58000901ac01cce2fd08a3df06000a05c40196fba360abd12ce7f31ebd91139a9f0f000a05c401dfbd02000801ac01f301001a01ac019001020000000ef92bc50986099d8fd790f106e2948494f50389dac7dafb01ec9cde9cfd7bdea595a3389f9cc3ed21dfc4a8db0b9fec8dc90ad6bef99b0a829aa6ab03c7bfd38903abb3b7b901c39ba3cd74c89ae155000901a601d3bad708a488bf07000901a60197b88960abd12cf9f91ebd9113a1fd0ca1a112000701a601e09702000601a601200ef903001901a601108902000601a6018b2bd7098606eaa79ccfff038db4debbd101eeb99f8a977cf3a8d4c938e2fb9ae7228896dcf10badb29efb0ae3acdeb10a8ea2c9e103cbe49fbb03afb698cb01c586b28775d4ccc348000901a601e7c1e508ae859d07000901a60198eebb60abd12db08b1ebd9113b9970cb08312000801a601a501000801a6018b01001a01a601f501000602f2018d2bd9098606eb9b918fb9038de9b6a9f701eed8edb2e17d83f094bf38eabecf91228cd8e2d70baef2f69d0ae4e3cd970a8fce94e703cca199dd03afefb1cd01c5a0c1f175e4999548000901cc01e9df8308af938b07000901cc019982dd60abd12db68d1ebd9113bbe10cb1d512000701cc01e2c302000601cc011f0f8d03001a01cc01f301010000110e1d130449120a0e02010101020e00000010053513060f0201181701050c0402021028000a03e8010f9d2be9098603918ef59ca701f0d5dff7b17e88ac93ef39a6d9f1e122b0e991870bbaf8b0ad0af09ac3c72b000701a00188ebed03000601a001c6f1c0c15ce895c908000901a001fbc8f308b881fb07000a01a001a4ed60abd12de69d1ebd9113d0b10e001401a0019d01001a01a001e101010000000f9f2beb09860391c3cd8acd01f0f5ae9ffb7e98f3d3e539ae9da68b22b5ab96ed0bbcb987cf0af1d1b2ad310006019b01d0c5e68f040006019b01c78bd0ab5cf4ae83080008019b0110fde69108b98fe9080009019b019ab98f60abd12dec9f1ebd9113d2fb0f0012019b011e0f9f03001a019b01df0101030006019b010fc902000fb52c8109867fcf8692f73a8182e5d922e781d6cf0bcd80c7c50b81acf58f06e5a9dbf303d5e4a78502a1e39ed101c9aafeb95dfabb8139fa9fdd1aabf7931196a7db08c5a8a303e1da9502a182f3019c988560abd12eaeb51ebd9113efa90ca0e5068c9d02e2d301d4e56fbb32d51eb31c0fb50a9109c10983038101e701a5694d372321150f0b07050301130fc80102000001070081019b00350101000100
      (by decide) ⟨923, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block49 (.nil))
      33 2214 0x605e101b92a8509861eb88fa6ef8912a1d5fddc9f08a6c9fefbb1068b9cd4c9b502e298d4febb01d4c1ffe5bd6fa8d59ce332ccd5a4ad1eadfffc9b0a8faad48909cdabecdb0981c281eb0399e3f9c90380c0d5f901afcfb48d6fe189f13ac591af5e000501b801fbcac703000e01b8019ec955e5c328b8b918a1ef0b001401b801b901001a01b801a101000505e4019f02000dbb2a8709861ebcd2edacab12a4b1db9acd08a7e886c6a3068c90c988ef02e2cdacece101d4e1ce8e876fb99cdcd932d498d8d71eb2c282810a90ebabab09cee2dbc10982edccf1039aa0f3eb0380f9eefb01afe9c3f76ff1d9e33acdebfd620005139301fdfac503000d01b80188b2eb55e5c328bebb18a5bd0c001401b801bb01001a01b8019e01020000128d02000dc52a9109861ed3a4cdded512b1fcaed2b308adfeacbcdd0690d48fc69102e4d4e4949f01d5ffd5d8f9708c829ca732f9e9dea91ec98c9eff0a98aedfd509d5f585bf0989c7c48f039cd1d795038397ec8501b0ec938970c4e99d3af9b18368000501b80189eabb03000e01b801989555e5c328dcc518b7c30b001401b801c501001901b801128c02000507c701ff02000dcd2a9909861ee5b2e7d3dd12bceba4cbeb08b2f6cae8a50694a3e1c3f902e6a7c3cdb701d6fe8efba170cea09bff3397f7afd11edb94b6970a9eb1bcdd09dbd0c0d7098ef5f0a7039ec5c09d0384fcd08d01b1d4d2b17187a8e53b9c9bbb62000501b90193aab303000d01b90189e99d55e5c328f4cd18c5fb0c0014068f01cd01001a01bc01fe010203000604d601000dd32a9f09861ef2fdbb8bc312c4febd86f508b6d0e1c8fb0696ffbf82a702e7c5cb98a901d7dcf9f4ff70fff6dbe133aec1cccf1ee8dac7c90aa2f3c2c309dff58d890992f8d1b9039ffcaf830386a89b9301b2a381ef71b998bb3bb6aba560000501e2019abaad03000e01e201a68360abd12986d308001a01e201d301001a01e201f30101000012445e110305161b020409070212000512010d0c023029061119040306060c010e0f000a0d8e010dd92aa509861f80c88ec3a912cd91d5c1ff08baaaf8a9d10699db9cc0d502e8e3d2e39b01d8bbe4eedd71b1cd9bc333c58be9cd1ef6a0d8fb0aa7b5c8a909e499d9bb0996fbb2cb03a1b39de90387d3e69901b2f1b1ad71eb88913bd0bb8f5f000501b801a1caa703000d01b8018ae2e960abd12998d909001a01b801d901001a01b801e90100050d85010ddf2aab09861f8e92e1fb8f12d5a4edfd8908be858f8aa7069cb6f9ff8302ea81daae8d01d99acfe8bb71e3a3dba533dbd686cb1f83e6eaad0aabf7ce8f09e8bea5ed099afe93dd03a2ea8ccf0388ffb19f01b3bfe0eb729cf7e75b000901b901a8daa103000d01b9018b9fcf60abd129aadf09001801b901220ddf03001a01b901df010100000107008111c302000df12abd098612eddeb7aea708c993d3aca906a4ca92ba8d02eddbf18ee301dbb790d5d572f8a79acb349fb4ddc51facb99ec30ab9bddfc109f5ac8b8309a786b79303a78ed981038d8292b101b5aaefa573b2c6e962000901b501be8a8f03000d01b5018cd68160abd129e0f109001a01b501f101001a01b501c201000501b501b902000df72ac3098612f5f1cfe9b108ccedea8cff06a7a5eff8bb02eef9f8d9d501dc95fbcfb373a9fddaad34b5fefac31fb9ffaff50abdffe5a709f9d0d7b509ab8998a503a8c5c7e7038eadddb701b5f99ee373e4b6bf58000901b501c59a8903000e01b50192e760abd129f2f708001a01b501f701001a01b501b8010005049c01b302000dfb2ac7098612fba98ae68d08cfa9f9a2e306a98dd8f7af02efe3a8b6a101dcd598a0c773cb8cda9934c585e3971fc383bbc10ac18193eb09fcbeb58109ade0aeb103a9bfbcab038fa08fbb01b6adbeb77485d6a358000901b201c9fa8503000e01b201bbab60abd129fefb08001a01b201fb01001a01b201b201020000000dfd2ac9098612fe84e8a4bb08d0c880edd506aa81cdb6e902f09880a4c701dcf4e6c99173dbd49a8f34ccc997c11fc7c5c1a70ac2c1eb8d09fdf5a3e709af8bf9b703a9fcb6cd038fd9a8bd01b6c7cea17496a6955b000901b501ccaa8303000d01b5018dcfcd60abd12a84fd09001901b5010dfd02001a01b501af01010000119d02000e892ad50986138eab999acf08d7fcaeaf8106afb988b3c502f2d48fbaab01deb2bcbccd74bf8199d334f9ddd1bd1fe2d1e48b0acbc5f6d90a86bebccb09b791bbdb03acea94990392b0bec901b7e4ad9d74fa85c15e000901b501dac9f703000d01b5018ec99960abd12aa98909001a01b5018901001a01b5019c01020000118f02000e932adf0986139bf5ecd2b508de92d4a5bb06b3fccef0e702f4dbc6e1e901dfd0c487bf7591e6d9a1359faed78f1ff99c81890ad389ab830a8dd0e6c909bdebb2f903af9af7c30394cebbd301b8e6fcaf75cd94fb39fa9fdd62000501b501e6b9ed03000d01b5018faec360abd12ac7931ebd9112a4d70ca0e5068c9d02e2d301d4e51b000801b5019301001901b501118e0102000010fd02000e9f2aeb098613ac9c9dc8c908e5c781e6e706b9b489edc302f797d5f7cd01e18e99fafb75f593d8e535ccc3918b2094a8a3ed0adc8db6cf0a9699ffad09c5f0f59d03b288d58f0397a5d1df01ba83dbab76b0f4a73a97d4e91aabf79310f4d9e16b000e01dc01a88f60abd12aeb9f1ebd9112adfb0ca0e5068fa902e2d301d5d11a000601d901210e9f03001a01d901fc0102000072020309272c1d15030216010c0000000f1002020123200530180c02080101011026000a01b6010ea72af3098613b78b93c28108eabfa092af06bd83dbebab02f8eab5b0e501e28cd39da376b7b1d8bd35ead0e2b320a6b0bb850ae29093d70a9bf5bac509cb9fa1b503b3fcbe9703998ab5e701baec9ad36fc8d4bf3ab8aca11aabf7930ff88c8908a3dffb03e1da9502a182f30190f99755e5c32b83a712b8a30ca0e50692e102e2d301d6c96fbb32d51eb3200ea70a9109c10983038101e701a5694d372321150f0b070503011310f1010101ac003b0101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block50 (.nil))
      22 1985 0xa0d0203021817011814160204130401130302011415000701e20113fd02000cd3299f09861cd19a9cbac311978fddeff507e7ccfc8ffb05dd859fa5a702cd99d485a901c7f5e5cfff68dc96e0e12fcce7b7cf1cc7d7d4c909c2c7f1c30984bdda8908bd938eb90381bf9e8302e9dbda9301d983e9a569919fbb5f000501e10180c5f303001201e101958355e5c32685d316e9e50b000801e101b301000b01e101d301001a01e101fc01020000241d01091e0405100818031301020e00000039010e181206181818110106051102011028000b04d501d529a109861cd5dde2f7e51199ebbbaea307e8eb83daed05ddf993e4e102cdceabf3cf01c895b3f8c968ecdea0d72fd4aaebf91ccc99daaf09c488c8e50985f4c8ef08bebed9bf0381fc98a502ea94f39501d9a691f369a1efad5a000501bc0185b9b503001201bc01a9a555e5c3268bd516edb30b000701bc01a1f502000b01bc01d501001a01bc01f701000809a90113e902000cdb29a709861ce3a8b6afcb11a1fed3e9ad07ecc59abbc305e0d4f1a38f02ceecb3bec101c8f49ef2a7699eb4e0b92feaf588f71cd9dfebe109c8cacecb098a9995a108c2c1bad10383b3878b02ebc0be9b01da8d8bdd69d3df835f000501b8019493fb03001101b80180e68b55e5c3269ddb16f89d0c000701b801a3bb02000b01b801db01001a01b801e80102000013d102000ce529b109861cf9fa96e1f511afc9a7a19307f2dbc0b1fd05e598b7e0b102d0f3eae5ff01ca92a6bd9969f19aa0873090c68ec91cf0aa88df09d08e82f50991abbf9f08c99bb1ef0385e3eab502eddebba501dbb8d6e36aa6eebd64000501e101acd5c503001101e10181cbb555e5c326bbe5178aa30c000701e101a68502000b01e101e501001a01e101d001020000111802181e17070c1a1303010c000000060c06161c0105131818110403120401010127000b04d4010cf929c509861da79dd7c6c911cadece90df07ff888c9ef105ee9fc4daf502d582d9b4fb01ccceb5d2fd6b96e59fa330dbe899ed1d9dbec2db09df94ebc9099fd0939b08d6cfa0ab038ac5b18902f29ab5b901de8fecef6bcd8db15b000501b801ddd8d903001201b801968955e5c326f7f917aeaf0b000701b801ab9902000b01b801f901001a01b801a301010000139702000cff29cb09861db4e8aafeaf11d2f1e6cbe90882e2a2ffc705f0fba299a302d6a0e0ffed01cdada0ccdb6bc8bbdf8530f2b2b6eb1dab84d48d09e3d6f1af09a3f4dfcd08dad281bd038bfc9fef02f3c680bf01def6e6d96bfefd8764000501b901ecb39f03001201b901d2ef55e5c32789ff17b9990b000701b901acdf02000a01b9010cff02001a01b901960102030008039c018329cf09861dbdefb7f8f311d8a9a1c8c508859eb295ab05f2e38b989702d78a90dcb901cdecbd9def6be9cadef13181b99fbf1db488dfd909e6d89ff309a6e2bd9908dda997c9038cf694b302f4b8b2c301dfbbb7f56ca09ceb5a000501e301f69aa303001101e30183fbb355e5c327968317c0b50c000701e301ade302000b01e3018301001a01e3018d01010000233611070c020202012e04021412000503aa011d060105132a11050205011815030c0208031213000b0394018529d109861dc2b2feb69511db84ff86f30886bcb9e09d05f3d6ffd7d102d7bee8cadf01ce8c8bc6b96bfa929ee73188fcd3e91db8cae5bf09e898f79509a899abff08ded4e2cf038db38ed502f4f1cbc501dfdde0c36cb0ecdd39fa9fdd1ffb8de562001101b901848fd555e5c3279c8517c4830c000701b901aea502000b01b9018501001901b901138902000a0394019d29e909861df8ddcc95ad11fbd1e0f39b0895a594e2f505fec5f5d18902dcb786f6a701d187b7adb16dc0ec9def31e3a5c7e11deee3ab8709faa18ead09b9abddc708eedfe79703938ec9ed02fa9ff7dd01e2f9c7eb6df8abb55a000501db01b5f7fd03001201db0182ed55e5c327e49d17efab0b000701db01b4bd02000b01db019d01001a01db01d701010000220e07400838060a04020a00000016050c071b201101181b090309010e22000a04ad010da129ed09861e81e4d98ff11281899beff70897e1a3f8d90680addecffd02dda0b6d2f301d1c6d3fec56de1fb9ddb31f2acb0b51df7e7b6d309fda2bcf109bc99bb9308f1b6fda3039488beb102fb92a9e101e3be99876e99cb9939fa9fdd20bfdf8163001201b901abb155e5c327f0a117f6c70b000701b901b5c102000b01b901a101001a01b901cf0101000001070081000da329ef09861e86a89fcd931283e4f9aea50898ffabc3cb0681a1d38fb702ddd58ec19901d1e6a2a78f6df2c2ddd131f9efe4df1dfca9bcb909fee3949309bdd0a9f908f2e2c8a90394c5b8d302fbcbc2e301adeedf976eaa9b8b39fa9fdd69000501b801e794a503000d01b80186bfd355e5c327f6a317fa950c000601b80103b68303000b01b801a301001a01b801cb0101000012b902000dad29f909861e9cf9ffffbd1291afcce68b089f95d1ba850685e599ccd902dfdcc5e8d701d384a9f2816ec5a89d9f329fc0eab11e92f3d9b70a86a6c8bd09c4e2d3f708f9bcbfc70396f69bfd02fde9bfed01aeb2d5916efdaac53a90f1db1aabf7930fedaad308a3dffb03e1da9502a182f30187a4fd55e5c32894ad188c9b0ca0e5068c9d02e2d301d4e56fbb32d51eb3210dad0a9109c10983038101e701a5694d372321150f0b070503011312b8010201bb00290101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block51 (.nil))
      25 2087 0x1f0215020b25010e0a180202080a010210000901d401c102000c8d28d909861bb2ddf9da9d10b88595e9ab0bdef1b494b107bcb0f2d2e505bdacb1f8b902bee5d0f0f701bfa3b0c3e16498d0a3bf2dc5b090911ba9d089d7098df0839d08d2bdb4974c000601d401f0e9e6dd04000601d40194a8e6a149e1faf921c3e6b7148f8aa10ac4ecff14000501d401d996e77acfdd6d99a724b38d1ebd9115ebbb12000701d401a7c702000601d401c11eb3220c8d06001a01d401c0010200000303171306051002051418020a0804011016000703890115b502000c9128dd09861bbbe586d4e110bdbcd0e6870be2e295928507beed81e8c905bf949af7ad02bfcf80cdc301bfe2cd94f564b9dfa3ab2dd4b6f8e51bb2d495a30990f1b1e108d5ab91e34d000601b901f1e3dba104000601b9019ebd82c504000901b90195ddb50ac8aaeb07000501b901da88f37af8a16dbdb324bf911ebd9115f2d712000701b901a8d302000601b901050cab019101001a01b901b401000606b7019728e309861bc9afda8cc710c5cfe9a1910be8cba6cec307c2c798c99f05c1eff8b5db02c0ed8898b501c0c1b88ed364ebb5e38d2deb8195e31bc09aa6d50995b3b7c708d9cfde9506e5a9dbf302f39aca8702a1e39ed1019f8bb2834f83e5b929b2dfe7149fda930acdc7cd05a2b1b702dbb4857bb5876df3c524d1971ebd9115fdc10183000701d301aaa502000501d3013cf31eb3220c9707001a01d301a10101000006070e060628022808180a0f0c12000b01d5019f28eb09861bdbbdf481cf10d0bedf9ac90bf0ace8c9eb07c7bfb6f4e705c5bfcab3c302c2bfe7d1cd01c1bff1b0fb65add3e2e52e898ee78b1bd2a2bded099bb694cf08dfab99ad089aa5ef9d02f58eb38f02de8ccfdf01dfef858965e182a739fa9fdd1ffdc9ef68000901d501ec9ecb03000501d501868f6ebbdd24e99f1ebd91168bf90e000701d501acbd02000601d5019b1eb3230c9f06001901d5011589010100000302121d011d1003290b100103010e15000a0bfc010ca328ef09861be4c580fc9310d5f69a97a50bf49dc9c7bf07c9fbc68acb05c7a7b3b2b702c3a997ae9901c1ff8e828f65cee2e2d12e9895cfdf1bdba6c9b9099eb7c39308e298f6f9089cfd85a902f688a7d302deff81e301e0b897e56682a28b61000501d6018883b303000901d601ede99f03000501d601aed36edfe924f5a31ebd911693950e000701d601adc902000601d601af1eb3230ca306001a01d601fd010100000c030c1b46101c0303020e0203040e1400070aa70114e702000cab28f709861bf6d39af19b10e0e59090dd0bfbff8bc2e707cef3e4b69305caf785b09f02c4fbf6e7b101c2fdc7a4b7669180e2a92eb6a3a1871bedaee0d109a4baa09b08e7f4b29108a2abb1c102f7fc90db02e0e3e5eb01e1cabd9d66c4e1d365000501bd019cf6bb03000901bd01f0fec702a182f37cffdb6fa881258dab1ebd9116a1cd16000701bd01afe102000601bd01d71eb3230cab06001a01bd01e601000605f401af28fb09861bffdaa7ebdf10e69ccb8db90bffefecc0bb07d1aff3cbf705ccdeeeaf9302c5e5a6c3fd01c3bce3f5cb66b28fe2952ec5aa89db1bf6b2ec9d09a7bbcedf08eae28fdd08a582c7cd02f8f6859f02e1d697ef01e293cff95c000901bd01a7afff03000901bd01f2c99b02a182f37da89f6fcc8d2599af1ebd9116a8e916000701bd01b001000607a5013deb1eb3230caf07001a01bd01db01000605ee01bd298909861c9fb39598cd10f99ed9c1fb0c8dbabff8a107da82a8d89505d38a9deba902c8d68dc88701c59a8891d167a684a1cf2efa81f8811c968194e709b280b1cd08f4e297a708aeb3d4f702fca0dd8d02e4e6c6fd01e493d1bb5c000901c001cbf9ad03000901c001f88ec103000501c001b68d70cab725c3bd1ebd9116c28b0e000701c001b4d702000501c0013eb11eb3230cbd07001a01c001b50101000014ab02000cc1298d09861ca8baa2939110fed694bed70c91aba0f5f507dcbeb7edf905d4f286ea9d02c9bfbda4d301c5d9a4e2e567c793a1bb2f8988e0d51c9f85a0b309b581e09108f7cff4f308b18aeb8302fd9ad1d102e5d8f98101e4dce49766000901ba01d6b2f103000901ba01f9d99502a182f37eded170eec325cfc11ebd9116c9a716000701ba019ce102000901ba01230cc103001a01ba01aa01020000149b02000cc7299309861cb684f5caf71186e9acf9e107e098cececf05d7cde4a8cb02caddc4efc501c6b88fdcc367f8e9e19d2f9fd2fdd31caccbb1e509b9c3e5f708fbf4c1a508b58dcc9502fed1c0b702e784c48701e5cac0a160000901b701e6899703000a01b701899302000501b7019bb771a4d525e1c71ebd9116d4910e000801b701a701000b01b701c701001a01b7019a01020000000cc9299509861cbac8bc88991189c58ab88f07e1b6d699c105d8c1d8e88502cb929cddeb01c6d7de858d6889b1a1932fa796b1fd1cb18db7cb09bb84bd9908fdabb08b08b6b9979b02ff8ebad902e7bddd8901e5ef89cf5d000901b701eba5f903000901b701fceebd03000501b701afd971b6db25e7c91ebd9116d7df0e000701b7019ee902000b01b701c901001a01b7019501000501b7010ccd299909861cc3cfc982dd118efcc5b4eb07e3f2e5afa505daa9c1e6f902cbfbccbab701c796fad6a168aac0a0ff2fb69d9ad11cba91c39709be85ebdd0980998dd708b990ada7038088af9d02e8b08f8d01e6b89cab7c989fb539fa9fdd20f5dfbd0fe794a508a3dffb04feb99102a182f37fd89d71dae725f3cd1ebd9116defb0ca0e5068c9d039fed01d4e56fbb32d51eb3220ccd0a9109c10983038101e701a5694d372321150f0b0705030113148b010101b400310101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block52 (.nil))
      25 2906 0x16032e0212110408010f0123150d000709e9011f03180211060118041301061224030702011213000906c40118af020004000602900119d9b3c2ddbd0fb5d28eb88b0b81df9cccd107818e86c8850591f0da92d903d5f589c49b24000601ec010299f9b8f5dd06000601e601018094a5c19306000501e0013be7ab8dab05001901db010509d2010a01d6010509d2010501d10101c2e3bedb05000609d20194a2eb91018b909ac17c989fb55eadb8c558c4bf14003a01b5012f0bad03001a038901ae010c0104172504050101020e0b010102010f0212054d8c9ac898b70bad27f9098602ab84d7c2d701b3b681a8815dfde8a79f2adc8cc0b119d0edf3b708c5cfa6bd088df3edf707cdf1b9c702d9fbf9fd02c4d0bded01cfcaafcb5b000501d40198e5991fb9e89712efbec109a39baf04bf8ef102c3e4c77382fd6bf6ed2292ad1ebd9114be9b26000701d4018da702000601d401e11eb31e0bad06001a02f80197010400000006000601d90119e6fe9695a30fbde5a6f3950b87c8ae898f0784e89da8db0594ccb7d18703d7edba838524000601b501029b8ebcb58306000601af010180d884988d06000501a9013c86f9b5f505006501a4012701001b01a4011893010c8d024db4fac2bfe90bb327ff098602aca2df8dc901b494eca1df5eafbee7812af2d6ddaf19deb484e908ca91aca3089298baa907d1f49ad902dbb2e8e302c5fc88f301d0b88bd57c989fb545bdaec71fcab88912f9bb9f09a88ef104c1beef02c58fd973bfe36caff322a4b31ebd9114c98576000701f1018ef902000501f10138ff1eb31e0bb307001901f1010c8901030000190102280a230b011305190e06010315000b0eab0117df020004000601d9011a8293bd84ef0fce8bd7e9a90b939ad1828b078c9ccaea87059a83f2cde303dbde9b80d902aedeeea3ad029db8c3b3cf30000601a9010181dfc1c68106000501a3013cc6968789050065019e01270bbf03001a03c001de010bf3024e86bab78ecd0bbf288b098601b5d2c2959b5f92ebe6c52b9feb97ab19f9c0a7cd08d395b7ef089ae1d38d07d9f9dcfd02dea0c6af02c8d39eff01d293c3e944000503b50186c1a31febd7ed138db4db09b1f5f504c69eeb02c7e5fd74b9af6da1ff22c8bf1ebd9114ded926000702a201929d02000602a201bb1eb31d0bbf06001a03b501ef0104000012010102022d20220601280802010e1400050901010700810400050b950106028b011a98e59db7990fdbd6aba18f0b9cf4c3bc9d0792b2f0e0c1059ec7b98b8503defc96bedf02b0e6a5caeb029fb0f3f2b901b6f0c9e08d0182d0b4d6f75fe5d1a6933cfaedf5af46001901c501050681010a01c001050cc4010501bb0101c6c3f79f01adeedf97019790c8dd018de7b0cd7c989fb5609697815a9ef0b14f83e5b946c3bbc54296d2b539fa9fdd300035019301320bc903001a02ea01b501000502ea01caafd8a5cb0bc9289509862bc5bc9cfd1a908ac4cb08dad8ec9908a1f3fd8b07e0d3d49b02e0d1a9d902caf19c8901d3cab2cf33000501d701c3bbc52087b2ab139e84cd09ba8be304ca99bd02ca839b759ed96e818922e6c91ebd9114f0df26000701d70194fb02000601d701ed1eb31b0bc906001a02e501da0103000017ad020009000701d9019da8e3f4bb0fdeb288dfbd0b9eecf3fb870793d0f8abb3059fbbadcabf03dfcefbfead02b19afdb991029fe2cab29b01b7909888d70182e6fef3f55ff698e6893d85b2d89d2bccffd1a74a0060018e01270bcb03001a02ea01ac010bdb024ed7faabddb10bcb289709861a94cccab108dc99c3bb08a3aaebf107e1ff9fa102e18ea3fb02cbaab58b01d3eefbfd34000501dc01cfd3ff208cf7d113a1ae9709bbdcf904cafee702cabca175b2fb6e948b22eccb1ebd9114f4ad26000701dc0195c102000501dc0139f71eb31a0bcb07001901dc010bd601040000179d02000bcf289b09861aa6aff0eeff0fe3e9c3dc990ba2ddd4f8db07968d87c19705a1a396c9b303e0f4c6fdc902b284ad95dd02a0c5f7b1df01b7cfb4d9eb01839493adf16097a7e5f53d9abc9df92bdc86b9fb1a9dd0d5fd08df9af1ff08a698c9bd07e4d6b5ad6f000606c801e28898bf02cc9ce78f01d4b88ed90e000501d701e884f32098829d13a881ab09beffa504ccc9bb02cbaead75dbbf6eba8f22f8cf1ebd9114fbc926000701d70196cd02000601d7018b1eb3280bcf06001a01d7019c01020000179502000bd1289d09861aaaf3b7aca10fe6c5a19ac70ba4d685b7c50797ab8f8c8905a2978b88ed03e1c7acbd9702b2b985848302a0f7cdf1c101b7ef8382b50183aaddcaef60a7efa5eb3da58180e72be3c9eea51aa292dbe308e0dbc9a108a7cfb8a307e68280b302e2c592e102ccd6809101d4dcd8877c989fb546f49dad209dc7c313abaaf509c0d0bb04cdaee502cbe7b375efe16ecd9122fed11ebd9114ff9701a8000701cf01979302000601cf01951eb3270bd106001a01cf019401000606af01d528a109861ab3fac4a6e50febfcdc97a30ba8c6e6b5990799e79ea1ed05a3fef487e103e2ecf7bcb302b3a2b4e0cf02a1dafaf18501b8ae9fd3c90183d7f284eb60c8fea5d72bf2d0d6f91aab96e7af08e3dcf7e508aabd95ef07e8d996bf02e3bf87a502cdc8b29501d5a5eae37c989fb5478ccea120a8d28f13b1fe8909c3f2e704cef9b902ccd9bf7698a56ef395238ad51ebd911586b30199000701df01989f02000601df01a91eb3260bd506001901df0117850101000011030a12060f09300e070318021501011017000a07c5010bdb28a709861ac1c597decb0ff48ff4d2ad0baeaff7f1d7079dc1b582c305a6dad1c68f03e4e5a7fb9d02b4c0bcabc102a2effeb0ab01b98d8acda760fad4e5b92c899af3f71ab8dcf8e108e89efdcb08aee1e2a102e4f5f68b02cef3fd9b01d693c6ed018fc3fee747b197cf20b9a28113bbfae70a99a7f979000501bf01ce84d176d58b6fac9b239cdb1ebd9115919d12000701bf0199f102000501bf013ac71eb3240bdb07001a01bf01ed01000504c0010be728b309861adcdabece971084b6a5c8c10bba829aead307a4f5e2c3ef05ac928cc2eb03e8d688f8f102b6fccbc1a501bacae0c0e361de81e4fd2cb6afadf31ad3e99bc508f1a3899708b7aafb854f000601c201e7e3d3d704000601c20190d788a347faaaab20dac1e513cff4a30aa3e1bd14000501c201d0daf577ced7709ea723c0e71ebd9115a6f112000701c2019d9502000601c201831eb3230be706001a01c201c101010000169702000bf328bf09861af7efe5bde31094dcd6bed50bc5d4bde3cf07acaa90859b05b1c9c7bfc703ecc6e9f6c502b9b8dad78901bc88b6b49f62c1aee4c12ce3c3e7ef1aeef5bea908faa794e308bff493e958000601bf01ead1b1a304000601bf0191ea91df48c3bd8720fbe1c913e3eddf0aae9b8114000501bf01d3b19978c8a36baed923e4f31ebd9115bcc512000701bf01a0b902000601bf01bf1eb3230bf306001901bf01169601020000000bfb28c709861b89fdffb2eb109fcbccb88d0bcdb5ffdef707b1a2aeb0e305b59999bdaf03ef91fff4fd02bb8bba90a101bd86efd6c76383cce4992d81d1b9971b80fdd5c10980a9f1eb08c5cfcf8156000601b901ecc59aab04000601b90192cc988748f49eef2191f6e113f194870ab596d914000501b901d595b17999ab6bf6f123fcfb1ebd9115cafd12000701b901a2d102000501b9013be71eb3230bfb07001a01b901fb01000501b9010c8728d309861ba593a6a2b710aff1fdaea10bd988a2d7f307b8d6dbf28f05bad0d4ba8b02bdc7c9a68501bec4c5ca8363e6f9e3dd2daee5f3931b9c89f8a50989adfdb708ce98e7e506e5a9dbf302efb2f7f702a1e39ed10193dfa1c349bdb1cb21b396c514858dc30abfd09d05a2b1b702d7ebd57a92f76ce39524a1871ebd9115e0d10ca0e5068c9d03a5f501d4e56fbb3ca31eb3220c870a9109c10983038101e701a5694d372321150f0b070503011315d3010101b6002f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block53 (.nil))
      25 3466 0x4010302111f1602090c020104131902130412000a1aa6011c95020004000601d8011896daec938706000601d2010aaea6f7bf8306000c01cc0103ba8cfd958106000601c6010289a1b1bfe706000601c00178c9ade2e905000501bb0138a29df2b105006501b6012701001b01b6011c94010e930248c490c4b9950ad727a309860ec0e9dabed106cc81c0b3df04eaf8c8ea9b0299ab95bbf501a8e6d9d79358b5e5eacd2898b9f6a3188ed5fa950884f1fe8707d0bcd1d507949f9ec502c5bef0c702b1b58a9701c3a5dd915d000501f1018cc9db1dcbc4b511e0c2d308dcf8fd049d89e302b0cfc56c9bc765c597208fd71ebd9113a38126000701f101f5e502000601f101b31cc3210ad706001901f1010e8a02000506d0010601f60118a4a5bfcaed06000601f0010ab49088fbc106000c01ea0103bc85add3eb06000601e401028ab6b4ff8d06000601de01798d8cb9e305000501d90138c1ec9afb05001901d4010503c8010a01cf010506d0010501ca0101b886e6ab05000606d0018c8df2810183bbdbb109003d01b6012d0add03001a03af01eb010df70248ecf0bee0c70add27a909860ec8fcf2f9db06cfdbd794b504edd4a6a8c9029ac99d86e701a9c5c4d0f158e7bcaaaf28af8493a1189c9c8bc70889b483ed07d4e19e870798a1ffd702c6f5dfad02b2e0d59d01c493b99b5c000501f901b193891ddc94a711eabfb108e1ecbf049fb9e102b1fad76cd8ad65fe9d20a1dd1ebd9113adeb26000701f901f7b702000601f901d11cc3210add06001a03a901f5010300000806130c03171915031402220512000505d6011201000b07a3011bb7020004000601dd0118b6b3d9bff50ed3ebe8f3930abbf1caf6e912000c01cb0103bed0c3d2a306000601c501028bfd8efe9506000601bf0179e7b5addb05000501ba0138ebffa6b305001901b501050388014c01b0012801001b01b0011bb6010ddf0249a39b8cbfdf0ae527b1098606d4d3f5bffd04f1a3f8a6b1029c9bfcbfff01aac3fdf39959a9daaa8728cd91e4c918aea4a2df088fb6e0f507dabcd99f079dd0abef02c8e9c8b502b4c5b9a501c5a5ded37c989fb541e1f4f11df2a9bf11f7e5d908e8b19704a2cf8902b3deef6da9b566caa520b9e51ebd9113bca30182000702bd01f9cf02000502bd0135f91cc3200ae507001a03fc01db0100050a9d010602d10118df93d3e7a70eeca5b2a4b10acdacffaca312000c02bf0103c4b9d58ee106000602b901028fbc99bc8706000602b3017bb2d1b2c905000502ae0139caeaa09105001902a901050d9d010a02a401050d9d0105029f0101bbc4f6a105000610cd018ee1bfe30185faaff37c989fb55aeccbbf559faa8f4f83e5b942cfd0fb3ec1d28b39fa9fdd2fcb95a12cd3bad129b2dfe71ea499951cc6d9c71cb58e851ae5a3971aabf79318eb9ff11295dbf31186a2830fe794a50cfd9d890c96e1b90ba58ebf09c29ded65002d01bf01400af703001a03ac01c7010102040401010c0520500e02090c040810054a9dbafbb5f50af727c3098606dfe2b9e1ff04f9b790e1bb029ff693a0d501ace0bee0b35abedde9ad2990f0bbc318d6f6d6f5089cfcf2a707e7aabeb507a9d8cfa502cd8e94e702b8c89ab701c7eef2f17c989fb542cfd0fb1ea499951295dbf308f78bdd04a9df8302b7e0a56edfe767f5b720eff71ebd9113dce10190000601ed0102fec503000501ed0136d31eb3200af707001a039d01a3010300007815021405171801060f0318070507061000000019000603870100001a8f020006000601d30118f5e5b499d10ef9f085dc970ad786f1e6b512000c01c10103c7d7d0cce706000601bb010291b4c9faf106000601b5017ca3c4c3bf05006a01b0012601001b01b0011a8e010d9d024ae1b09cccf30b8127cd098606e5f8dfd8b904fdfad79edd02a1fdcac89301adfec6aba55b91c3a8fb29b6c1c19518edc0f3f308a4c0a6d107eebce8b307b0b2c6c302cfbef89102bae697c101c9a5e1d757000501da018ccb9d1ebff3d312a6abe508ffa1cb04add9d502b9fdc36fc59168d4c1218e811ebd9113eee726000701da0181a302000601da01851eb3200b8106001901da010d87010400000107008119c302000e000601d8011995bea1c6bf0f8cf29490d90ae4d1c59e9b06eecb94e4d718000601c00103cc9b978a8906000601ba01029490a7b99f06000601b4017dc1cc8eb105000501af013ac9a3c2b905006501aa01270b8f03001a02fd01c2010ce5024bc0bae4d3bd0b8f27db09860584a686daf302a4eeb1cc9d01afdbeac7ab5c85b7e8b529eb99afbb198d8f9cbd08af8589bf07f8bceffd07b9e3d3ed02d2e9cfff02bdf6c6cf01cba5e39950000501d301e1f6b31ee6d8dd12bdceeb098ad9e504b39efb02bd8ced70d2ff69d9cf21b88f1ebd9114888926000701d301858d02000601d301cb1eb31f0b8f06001a02fd01e10100051084010601d801199ec5aec1830f92a9cf8db50ae8c2a69bef06f187a3fabb18000601c00103cdc0e289a506000601ba010294f3d4b8e306000601b4017deee0c8ad05000501af013adead889505006501aa01270b9303001a039401ad010cdb024bdbd08bc3890b9327df098605868defd9e702a5d7e1a8e901b09b8798bf5ca6c6e8a129faa0988f199693a88908b286b88307fbaacdc907bcbae9f902d3e3c4c302bee8f8d301cbeef5f57c989fb543faa7a71ef1e3a912c4a1ff098dfc9104b4e9cf02bdfef970fbc369ffd321c4931ebd91148fa57b000801ea019901000601ea01df1eb31f0b9306001a039401d60103000019a3020009000601ec0119a388f4fea50f9585accbe30aeabad6dad906f2a5abc5ad18000601d40103ce93c7c8f306000601ce010295a5aaf8c506000601c8017e85aae5ab05000501c3013ae8f1eb8305001901be010503b0010a01b9010503b0010501b40101bfc7d7b305000503b0013d01aa012b0b9503001a03ca01a2010cd3024be99adefaef0b9527e10986058781e499a102a68cb9978f01b0bad5c1895cb78ea8972a81e3ccb9199ad5adef08b3c78fa507fce1bcaf07bde6b4ff02d4a0bee502bfa291d501cc93bfa350000503dd0186bfe11ef7a8cf12c7cbc9098fcda704b5cef902beb7ff718fe56a92d521ca951ebd911492f326000702a00186df02000602a001e91eb31f0b9506001a03dd01d101040000040613051417030274041818020a020602031218000903d701198f020004000602990119ac9081f8e90f9abce7c8bf0aeeabb7d8ad06f4e1badb9118000602810103cfb992c88f06000601fb01029688d7f88906000601f5017eb2bf9fa705000501f0013afdfbb0df05001901eb010509d4010a01e60102a1e39ed105000501e10101c08ca8cf01adeedf9701929dcced01899b8add7c989fb55d8799d157a8c1814f83e5b9449ef0d540848dc52c003501bd013101001b01bd01198e010d0406141015010201010101110b02020e01020114054c84b085eabb0b9927e509860588e9cd989502a6f5e8f3db01b0f9f2929d5cd89da8832a90eab58d19a3d9b9bb08b6c8bde907ffcf99fb07c0bdcb8b02d59ab3a902c094c3d901ccdcd1ff64000501ec019ef0d51f82b39b12ce9edd0992efd304b799cd02bfaa8b71b8a96ab8d921d6991ebd91149a8f26000701ec0187eb02000501ec0137fd1eb31f0b9907001a039601c7010400000808321206180501121802170c12000909890118f1020004000601d80119b9dad5b0cf0fa2d08083c90af494c994eb06f8bbd1bbe718000601c00103d1b1c386f906000601ba0102979ddbb7af06000601b4017ef69df6a105000501af013b9dc9d9a905006501aa01270b9f03001a038001f0010cbd024cad908091ed0b9f27eb0986058bc5aad6c302a893f0becd01b1d8dd8bfb5d89f3e7e52aa7b4d28b19b19fcaed08bb8ac3cf0883f3e6ad07c4c0ac9d02d6d1a28f02c1c08edf01cdcaae8950000501d601c3ba831f93838d12d89bbb0997e39504b9c9cb02c0d59d71f58f6af1df21e89f1ebd9114a4f926000701d60189bd02000601d6019b1eb31f0b9f06001a038001b80104000018cb020009000601d80119cbe8efa5d70fadbef5fd810afbf68b909306fdb3efe7af18000601c00103d3fcd985b106000601ba010298e4b5b6b706000601b4017fd0c6ea9905000501af013bc7dce4e105006501aa01270ba703001a038201ca010cab024ce3bacdf1850ba727f30986058f94fcd4ab02a9e6cff7e501b2d796aea35dcc91e7bd2ac5c2a3b319c3a7e28508c18da0d70889cfa1c507c9eed8b502d8c58b9702c3a4f2e701cedcd3c17c989fb544f49beb1fa998a512e5c1e3099ea7ed04bcdef302c2b9b572c6976bbde72280a71ebd9114b3b17b000701d8018bd502000601d801c31eb31f0ba706001a038201a5010400000006000601dd0119d4effca09b0fb2f6b0f9dd0affe6ec8de706ffeffefd9318000601c50103d5a2a484cd06000601bf010299c7e2b5fb06000601b9017ffddba49505000501b4013bdce6aabd05001901af0106e5a9dbf305004c01aa012801001b01aa0118b7010c9f024cfecff4e0d10bab27f709860590fce5d39f02aacfffd4b101b396b2ffb75deda0e7a92ad4c98c8719ccabedd108c48ecf9b088cbcff9107ccc5eec102d9beffdb02c497a4eb01cfa5e69d7c989fb5458cccdf1fb4a2f112ec94f709a1ca9904bea9c702c3abc172eedb6be3eb228cab1ebd9114bacd0ca0e5068c9d038ce101d4e56fbb38d71eb31f0bab0a9109c10983038101e701a5694d372321150f0b07050301130c9b010301ae002f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,2,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 271 0x10ff0200053501f502120b1f17180c0d1807110d0506010e1100053701df021e010e071704150201220e0f07030e0510dd1400054701cd0100051e01c502080d041803180f091602300b02090102120005740110bf0200050601bd0100050601b70100053201b5021a1413060318150e190f15010c0510b31200051501a902040d02032b12254602010a0510a702030000109b16000506019302010000108d0700050601f70100050601f50100051e01e502130417141d02070b04023e040301030110050200000fe1020100000fcb022f0104141701100107170118130103010304100214050fc9020300000fc5021b0203040f20100911072b040d030601010212050fc302035700430101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block55 (.nil))
      35 311 0x1391020b03140830132c07020e030203030e05138f02030000138d021b040401161e180f040118180c0108010102122f00053301db0202040205011914040e090191131d010e0512d91500053001d302060207110715030e018002181c08010804130005790112cf0226051e012d070c081a0c09020c0512cd1300051f01bb0100051f01a50212050104550510051b02021401020e0512a30203000012a11a000506018f0201000012810700056b01f70215071602181f0901041b280602010e0511f51400052f01ed0211031c1106170215032b120402020301100502000011e3021309061a18301c070c0116030c0511e12a00051d01c50203010f01070118040c081503181802140102120511c30203000011bb1e00050601b50100050601b301000506019f02010000119102010900450101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block56 (.nil))
      36 304 0x15c5020815192b090e08021e0705070c0515c11300051901b902011503182708051417060f0201020e0515b51400052101a702010000158f022b0419182a0401010f0918030b0601041005158b0203000015830206020101201018482f010e081a04120310051581021e041a13040111070e0306011007011b1501120514ff0205000014eb02091d02181264110711210d0102060201100514e70203000014df6f00050601b90100050601af01000506019f01000506019901000506018f020100001481020417072c182e0f0103080a0513fd1600053101fb0212030601060f1b18171504180d0206010201121500053301ed020c04092709142d0403170b0f0c0513eb0203000013d50201000013a7020a07181305137b02260e08010b010e05020000139902013600470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block57 (.nil))
      36 309 0x19b30200050601a9020100001995020401170208231735020216010c0519911800051d01f7020301040215010217011c291b021004010101120518f30203000018d11e00050601bd0201000018b50211070216020a2616020e2402080b0101100518b1020a09170c0d012d241b0108040c0518af0205000018993300054a01e5020c03140443030221110a09040c0517e11200055201bb0210040a061847161109010c0603040e0517b902030203050218410d100201981216010e0517b70205000017b32e00050601a302010000179b022404042701141b191701060b07010e05179902030000178b0204090514181830481709100e08030e0517893300051701f30204130118185c2633010901010c0516ef0203000016c718000506019b0201000016810201000015d902010f00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1297,2,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block58 (.nil))
      26 1813 0xa9526e1098601e8c6ccc6bedf4dc299c294f549c8dba8f59f4583f18387ef18c2f3e2fcb51781a5d6ada50edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d95493aead9728e1f5d38916f9d2baef0893caddb507d39bbea502b5e3ade568000601d401b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908a782a70482f9f902a1f4ff66fee560d1d51ec9951ebd9112abf308ab9d068ed102e3df01d5b968cb32e91cc3260a9544001a01d401cb0101000020b702000a9726e3098601e8f4ade39da54dd1b9f6b4b749d798a1cce54591bbd6bfd518c7ddb5eef71785e99ceac70ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c354a3f5ed8d28e9f8b1d316fe94c0d508959889f707d4dc95c702b6a0a88770000701ce0193b1d154ced0df3e86bb9b1c9a9af510f6909308a8d3bd0483dfa302a2ae8567938760e4d71ecf971ebd9112afc108acef068c9d02e4a537000501ce0132f31cc3260a9707001a01ce01b601020000208f02000a9b26e7098601e9cff09cdab14deffadef3bb49f49292fbf118d1b0dbd3fb178ef0a9e58b0ee483d0cbfd34000701ce01f6d6c5c3ff029ed5f187d101ac80aa9e9754c584ecf928f9fdeee7178798cca10898b2e2fb07d7ddc48b02b79a9ccb2f000601ce01badcc4ad04000501ce019eec8f1ca5a5c110fce3a708abf5e90485a9f702a3a09167bbcb618adb1edb9b1ebd9112b6dd08b093068c9d02e5b12f000601ce01871cc3250a9b06001901ce01208e02000501ce019d02000aa726f3098601ebe2b7c991d54ecbbd98b0c74acaffe7899518eeaacd838717aa85d0d4d70ef5b394ced12e000701ce01fcbbdc9a9b02a1a6e48bf501adcabc879355a8b1ecbd29aa8ea6a317a2a4ef8508a282ee8707e0e1cfd702ba87fa972f000701ce01b7fcc103000501ce01e7feeb1cc6c5a51190dce308b5dced048a89f302a5f6b568b59761fce71effa71ebd9112ccb108b9ff068c9d02e8d52f000601ce01c31cc3250aa706001a01ce010504f6011f8b02000aa926f5098601ec9098e5f09b4edaddccd0894ad9bcdfe0db18f3949ff5c917aec99791f90ef8a5dff9df2f000601ce0104fdb79ffdf502a1def7a1fb01adec94adfd55b8f9acb329b29184ed17a6e6f4eb08a3d09ac907e2a2a6f902bac4f4b930000601ce01bcdcc5ef7c989fb53ef497a51ccc8acb119486ad14000501ce018aef9d02b482e368c9b966d6a11f85a91ebd9112cfff16000701ce01e99b02000601ce01cd1cc3250aa906001901ce011f8a010200001ed502000aaf26fb098601ed99bcbc8bed4f88bee9aecf4b84f3c9e7ad1981d198cd8f17bc93eac9df0f80fdc1fb8935000701da0180a9eba98302a387b0e48d01aed19da2bb55eacfec9529ca99a0cb17b4ad869d08a8b8a08f07e6e4acdf02bbfbe39f2f000601da01bdcaa1f97c989fb53f98e0d31cdcdabd119e838b14000501da018d9f9b02b482e369869f66d6a11f97af1ebd9112dae916000701da01eaed01d4e568cb33eb1cc3250aaf0e001901da011ed4010200001cc7020100001c9d02000ad727a3098601f4acd4faeee551b9c6fea4f74da6b6b7bea548c490c4b99519e29292bfb71896daec93870fbaf1a4d9a141000701d10193d0b6f38b02abeab09d8501b3f383ab8358b5e5eacd2aead08493188ed5fa9508c8c39ab70884f1fe8702c5bef0c72f000601d101c3a5dd9104000501d1018cc9db1dcbc4b511e0c2d30b000501d1019d89e303000501d1019bc766d6a1208fd71ebd9113a3810e000701d101f5e502000601d101b31cc3260ad706001901d1011c9c01020000000add27a9098601f5b5f8d18ab751e7a89b83bd4dd1eda1c4f748ecf0bee0c719f0cf8b96fd18a4a5bfcaed0fc3c986dacb38000701d40196c3829e9902ad92e9df9701b4d88c9fc158e7bcaaaf2b82d89ff1189c9c8bc708cdab9ffd0889b483ed02c6f5dfad2f000601d401c493b99b04000501d401b193891ddc94a711eabfb10b000501d4019fb9e102b482e36cd8ad66d6a120a1dd1ebd9113adeb16000701d401f7b702000601d401d11cc3260add06001a01d401f3010100001bbf02000ae527b1098601f6ecfdc484cf52a4a9ec81c54e8be184a38f49a39b8cbfdf1a83f5d6e18518b6b3d9bff50fcf93b4878309eab1d6a885059ab191ad8102aef3b6b7af01b5deedbae959a9daaa872ba2e39a9918aea4a2df08d3e0d285088fb6e0f502c8e9c8b502b4e9b9a101c5a5ded37c989fb541e1f4f11df2a9bf11f7e5d908e9b4eb04a2cf8902b482e36da9b566d6a120b9e51ebd9113bca30ca0e5068c9d02f9cf01d4e56fbb35f91cc3260ae50a9109c10983038101e701a5694d372321150f0b07050301131bbe010200001acf020100001a950212050309090e1a4613070c0604030e051a93020404040615110a02130354540c02080310051a8f0205000019c9020f0405010c0c30082807110e07010201100519c7020302a600310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1297,1,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 321 0x11810200053b01f502140b240d04141701280803060f010e1100053d01df020204020301180106121602303b08040118230806140510dd1a00054d01cd0100051e01c5020118170d0a1003040101240d02070f01100502000010bf1900050601bd0100050601b70100053801b50223250e03072d01010116020b0c0103100204120510b31800051501a9021710210a154001030d090a0510a702030000109b16000506019302010000108d0700052301f9020f09010d070418150217010118180413010112050ff71800053b01f5020100000fe5020c0b071210082e01013002070c040e050200000fe3021c0f100d13041207150101011417050b0109030114050fe13600051901cb020b082905061534180308060502010e050fc9020300000fc5020f050804480e3603010308050601010110050fc302033100430101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1297,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block60 (.nil))
      35 330 0x139102120e14011a0108141102171a020807081005138f02030000138d02070105160330140417010b1601070701102f00053101db020a0e08100b3d180b0b04080703020102100512d91600052f01d302162a0b010828250a0406070601020e0502000012cf02181c130411080b0d0d26010e03040e0512cd2a00051d01bd0100051d01a5022703062a05011807151401010c0512a30203000012a118000506018f0201000012810700056d01f70210040c0c0b0d160272060b0d180208060306120511f51800053301ed020b151c0c0c06080901181802070206030302120502000011e3020d03100c1804141632060e0103010e0511e12e00051701c50217052a060404170a06171d160c0511c31200052b01bb0100050601b50100050601b30201000011a1022c1f1b0a01010101151b140201020e05119f02030000119102012200450101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1297,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block61 (.nil))
      36 299 0x15c5021901191009040d021a07181809070801100515c11700051901b902020e0a24021811073009070304020e0515b51400052301a702010000158f0209020b0d01181858201701081009010c02011205158b02030000158302050220043d030a0e2a02020101010e051581021411191602581b05180c150304090e0514ff0205000014eb020c010116021a018d102c0e0a0514e70203000014e16600050601b90100050601af01000506019f01000506019b01000506019102010000148102130467010d050523010208050c0513fd1800052f01fb02050910081701180d0a0d0c18020701080601121500053101ed022d1c1c1102151e0905090a0513eb0203000013d50201000013a70219161a230d181a050206010601020e05020000139b02013400470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1297,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block62 (.nil))
      36 557 0x19b5021232180f08010a0d1907090204030e0519b30203000019ab02000b9527e1098601efd6c5c98caf4ff29798aee54be99adefaef4792caddebbf19a388f4fea517dbc3c9f9950f9585accbe3099ce2c2d6f504df8dc1fed102a68cb9978f0196a3e7f3e54edbf3b0bb2a81e3ccb915bbfcc7b308b3c78fa506e5a9dbf302d4a0bee5028ff3b6810188ea87c94486bfe11ef7a8cf12c7cbc909dcadd704f8e58702beb7ff718fe56a92d521ca951ebd911492f30ca0e5068c9d0386df01d4e56fbb37e91eb3250b950a9109c10983038101e701a5694d372321150f0b070503011319aa010200001995020e061e3b0903010b0a03180505060203020212051991028200051901f7021b01290607111618240c010101010e0518f30203000018d11a00050601bf0201000018b502100a042b1d1801191b0707080c0518b10207060113050d0d086d1801181f0902040201120518af0205000018993500054b01e50220070f02081029073308010604030e0517e11400054f01bb02030502180a1a0c46020a060107010e0517b9021709240c18040c3d0a01010601010e0517b70205000017b32d00050601a302010000179b020c0626180a0d1404280918010c05179902030000178b0211150905160218220608180f09010e0517893100051b01f3020a0829010b0129040f23010901070503100516ef1600051f01c702010000169d02061406230d1107340e02010101020e05169b0203000016810201000015d902012800450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block63 (.nil))
      26 2197 0x20cd02000a9526e1098601da9ac981d9af48de98ab9de54583f18387ef40e2f0bbe8bf1781a5d6ada515cbd093f8950de796cdb4e306a3a1c68cad04cd87c4bca1028be0c2848f01a0d3c19c894efafcf4e726a089b7b915c4b9abbf07d39bbea507a1aa89af02b5e3ade502a2d5d0d501b9eee8a374c3e0a53dfaa2e11c94d5cf10f2e6c908a782a70482f9f902a1f4ff66fee560d1d51ec9951ebd9112abf308ab9d068ed102e3df01d5b968cb32e91cc3260a9501b5001a01d501cc0102000020b902000a9726e3098602ec9ec1ccd8a301dac5c0fae89548ecc0a8f8874591bbd6bfd51785e99ceac715cfeffae4970de9f2aaf3913b0007089801cdfbb8fbdb028c9599f2b501a0f38fc4d34f8ac1d6fd26a7ccebe315c8d7ddc507d4dc95c707a2e0f89502b6a0a88702a38ee9d701ba93b1d174c3e0a53e86bb9b1c9a9af510f6909308a8d3bd0483dfa302a2ae8567938760e4d71ecf971ebd9112afc108acef068c9d02e4a56d000501d20132f31cc3260a9707001a01d201b80100060898019b26e7098602edadd1b5def701db9bb0ed85e1498990a4accb45acd0fdafa1178ef0a9e58b15d8afc8bc9b0defa9e5efed09a5efe899e704cfe3a1facf028cfec9cf8101a1b2ac95e754c584ecf926b6d3d4b7178798cca107d7ddc48b07a5ced5e102b79a9ccb02a4819bdb01badcc4ad71000501d2019eec8f1ca5a5c110fce3a708abf5e90485a9f702a3a09167bbcb618adb1edb9b1ebd9112b6dd08b093068c9d02e5b12f000601d201871cc3260a9b06001901d201208f02000601d201a726f3098602f0db80f0f2f301dd9d80c3dec549df8096ca9745fe90f1fe8517aa85d0d4d715f1eeb1c4a70dffd096e68109b0e6959da304d59adcf7ab028fbad8e4e501a2f08289a355a8b1ecbd26e3e88eb317a2a4ef8507e0e1cfd707ae97eec502ba87fa9702a6d8b1e701bcb7fcc171000501d201e7feeb1cc6c5a51190dce308b5dced048a89f302a5f6b568b59761fce71effa71ebd9112ccb108b9ff068c9d02e8d52f000601d201c31cc3260aa706001a01d2019d01000609ea01a926f5098602f1a2c8e5b69d01ddc7f8bcedab49eda894a4b9468bdbc5b5eb17aec99791f915f68e98b0a90e82abf4a4af09b2cf9cdded04d68ed1b6e5028fefb0d38b01a38fd0b1ed55b8f9acb326ebabc2dd17a6e6f4eb07e2a2a6f907afceddab02bac4f4b902a791cae901bcdcc5ef7c989fb53ef497a51ccc8acb119486ad08b7ae83048aef9d02a6afbb68c9b9628fe91f85a91ebd9112cfff019c000701ce01e99b02000601ce01cd1cc3260aa906001901ce011f8b010100001ed702000aaf26fb098601dec8e0a899dd4a98a08db39f46b4bbbfdd9d17bc93eac9df1682edccf4af0e8abf8cdfb909b88ab39fcb04d8eaaef59302918db89dfd01a3eebbabcb55eacfec952781f5dfdb17b4ad869d07e6e4acdf07b3f3a9dd02bbfbe39f02a8bd95ef01bdcaa1f97c989fb53f98e0d31cdcdabd119e838b08bca1c5048d9f9b02a7dacd69869f62c8ef1f97af1ebd9112dae901a0000703a501eaed01d4e568cb33eb1cc3250aaf0e001901d4011ed6010200001cc902000ad1279d098601e4a2d7b395a34c8bc7e6b1e1489bb0ca91e343e19ee3e1f318899098dba116cb8aa1a0d10eb8d6c283c73b000701d101e89cebabed02988d8df18301a887eeddb552cd8bf5fb2881efd9a516c3c988f30880aff8a107cc9885a302c48881e102b089bf9101c2b881877c989fb540e880ad1dbaf4c311d6c5f508d885bb049ad9e502afa4b36bdee1658c911ffdd11ebd911398970ca0e506b2dd02f49301dfa56fbb35951cc3260ad179001a01d101c801000603a501d727a3098601e5a3bf9ec1d54cb6bfdfc0c748c490c4b9954487bd81ae851896daec938716d7e9d5e4d70ec0e9dabed130000701d401eaf8c8ea9b0299ab95bbf501a8e6d9d79352fbda9cbd2898b9f6a316d0a49f850884f1fe8707d0bcd1d502c5bef0c702b1b58a9701c3a5dd9139000501d4018cc9db1dcbc4b511e0c2d308dcf8fd049d89e302b0cfc56c9bc765c597208fd71ebd9113a38126000701d401f5e502000601d401b31cc3260ad706001901d4011c9d010100001bf502000add27a9098601e6a4a789ee874ce1b7d8cfad48ecf0bee0c744addb9efa9718a4a5bfcaed16e4c98aa8dd0ec8fcf2f9db3b000701d101edd4a6a8c9029ac99d86e701a9c5c4d0f153aaa8c2ff28af8493a116dcffb5970889b483ed07d4e19e8702c6f5dfad02b2e0d59d01c493b99b39000501d101b193891ddc94a711eabfb108e1ecbf049fb9e102b1fad76cd8ad65fe9d20a1dd1ebd9113adeb26000701d101f7b702000601d101d11cc3260add06001a01d101f401020000000ae527b1098601e7d086eea99f4d9ad7cfb8b549a39b8cbfdf44e0d8f18aaf18b6b3d9bff516f5c8a5d8e50ed3ebe8f393099ce2c2d6f504f1a3f8a6b1029c9bfcbfff01aac3fdf39953e8bbcbd728cd91e4c916edf8fdaf088fb6e0f507dabcd99f02c8e9c8b502b4c5b9a501c5a5ded37c989fb541e1f4f11df2a9bf11f7e5d908e8b19704a2cf8902b3deef6da9b566caa520b9e51ebd9113bca301a2000701cc01f9cf02000501cc0135f91cc3260ae507001901cc011bbf01010000000af727c3098601ead2beb0aeb54e9bbfbae4e74a9dbafbb5f518df93d3e7a7179be6c3a4f70eeca5b2a4b109f9d0c1b4b304f9b790e1bb029ff693a0d501ace0bee0b35abedde9ad2990f0bbc318d6f6d6f5089cfcf2a707e7aabeb502cd8e94e702b8c89ab701c7eef2f10185faaff342cfd0fb1ea499951295dbf309c29ded04f8e58702b7e0a56edfe767f5b720eff71ebd9113dce10ca0e5068c9d02fec501d4e56fbb36d31eb3250af70a9109c10983038101e701a5694d372321150f0b07050301131acf010100001a950205011929060b0c021802040406090e051a93021e13041a0118110414011c0407010701060112051a8f0205000019c9020302131c031503101907180a060101050101120519c70203029d00310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_11Block64 (.cons rankEight1155Head1217component_11Block59 (.cons rankEight1155Head1217component_11Block54 (.nil))))
      20 2192 0x20c10200040006028d011781a5d6ada506000602870109eea2b7a5d906000c02810103a4e0e7e1f306000701fb01fcba8b87c505000601f50172e09ca6ab05000501f00135c6c0b48305001901eb010506cd010a01e6010506cd010501e10101aeb3b0b305000609fa0184e1b8997cc9a2c97c989fb554be80ed4fa2fedd4f83e5b93dfaa2e13a91909120000509fa01a0bdb303003501b601330a9503001a038c01c0010005038c0183f18387ef0a9526e109860de796cdb4e306a3a1c68cad04cd87c4bca1028be0c2848f01a0d3c19c895493aead9726a089b7b916f9d2baef07d39bbea507a1aa89af06e880f1ff02b5e3ade502a2d5d0d501b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908a782a70482f9f902a1f4ff66fee560d1d51ec9951ebd9112abf308ab9d068ed102e3df01d5b968cb32e91cc3210a950196001a038c01a0010005038c01ad020003000601d8011785e99ceac706000601d20109f09ae7e4c306000c01cc0103a5b3cda1c106000701c601fcebe1c7a705000601c00172f6e6c3a905000501bb0135d18596f105006501b601270a9703001a039601ac0110a1024591bbd6bfd50a9726e309860de9f2aaf39106a4bfcdd79f04cdfbb8fbdb028c9599f2b501a0f38fc4d354a3f5ed8d26a7ccebe316fe94c0d507d4dc95c707a2e0f89506e9acbd8502b6a0a88702a38ee9d701ba93b1d154ced0df3e86bb9b1c9a9af510f6909308a8d3bd0483dfa302a2ae8567938760e4d71ecf971ebd9112afc108acef068c9d02e4a50190000501e00132f31cc3210a9707001a03910196010400002085020009000601e201178ef0a9e58b06000601dc0109f48bc8e29706000c01d60103a6d998a0dd06000701d001fdcf8ec6eb05000601ca0173a3fafda505000501c50135e68edccd05001401c00106ec83d39105000503ad010a01b6010503ad014201b1012901001b01b10120840110850245acd0fdafa10a9b26e709860defa9e5efed06a6fbdced8304cfe3a1facf028cfec9cf8101a1b2ac95e754c584ecf926b6d3d4b7178798cca107d7ddc48b07a5ced5e102b79a9ccb02a4819bdb01badcc4ad58000503e7019eec8f1ca5a5c110fce3a708abf5e90485a9f702a3a09167bbcb618adb1edb9b1ebd9112b6dd08b093068c9d02e5b12f000602ab01871cc3200a9b06001902ab011082010400003c080f16031301011a01180c01050103020112190009079e011f930200040006029c0117aa85d0d4d706000602960109ffddebdb9306000c02900103aac9f99eb1060007028a01fff995c5b705000602840174abb8ab9905000501ff0136a5abade105001401fa0106f48995b505000503cb010a01f0010503cb010501eb0101b0e89df10500060aa00186ccc6d37ea5f0e37c989fb555d3cfef50afb0bf4f83e5b93ee7feeb3af889fb39fa9fdd2ceeecf12a8cd0a12c003501bc01340aa703001a039c019201040715120a0609100f1107010c0545fe90f1fe850aa726f309860dffd096e68106aeb08aaeaf04d59adcf7ab028fbad8e4e501a2f08289a355a8b1ecbd26e3e88eb317a2a4ef8507e0e1cfd707ae97eec502ba87fa9702a6d8b1e701bcb7fcc162000501e001e7feeb1cc6c5a51190dce308b5dced048a89f302a5f6b568b59761fce71effa71ebd9112ccb108b9ff068c9d02e8d52f000601e001c31cc3200aa706001a039101c9010400001f81020009000601e20117aec99791f906000601dc010a81d69c99fd06000c01d60103ab9cdeddff06000601d0010280aaec859906000601ca0174c282c89705000501c50136aff090cf05001401c00106f5b4e0bb05000506d5010a01b6010506d5014201b1012901001b01b1011f80010fc302468bdbc5b5eb0aa926f509860e82abf4a4af06afce91f9a104d68ed1b6e5028fefb0d38b01a38fd0b1ed55b8f9acb326ebabc2dd17a6e6f4eb07e2a2a6f907afceddab02bac4f4b902a791cae901bcdcc5ef7c989fb53ef497a51ccc8acb119486ad08b7ae83048aef9d02a6afbb68c9b9628fe91f85a91ebd9112cfff01830007029601e99b020006029601cd1cc3200aa906001a03c701c0010400000e06020218142f0f0c07130c010902011016000514010605010415032608014b0e0404010e0006140113020202140430131b01011305190e0f001006de010601d30117bc93eac9df06000601cd010a87bfadd6bb06000c01c70103ad958f9ce906000601c1010281bfefc4bf06000601bb017585e19f9105000501b60136cfbeb99905006001b1012601001b01b1011ecb010fb50246b4bbbfdd9d0aaf26fb09860e8abf8cdfb906b3a8a8d9f704d8eaaef59302918db89dfd01a3eebbabcb55eacfec952781f5dfdb17b4ad869d07e6e4acdf07b3f3a9dd02bbfbe39f02a8bd95ef01bdcaa1f97c989fb53f98e0d31cdcdabd119e838b08bca1c5048d9f9b02a7dacd69869f62c8ef1f97af1ebd9112dae90ca0e5068c9d02eaed01d4e568cb33eb1cc3200aaf01980019028d010fa502000503d2010602a10118899098dba1060006029b010aa8bde682c506000c02950103b894ccd697060006028f0102888cae80c10600060289017885cf8bef0500050284013882cfc9e705001901ff0106e5a9dbf305000a01fa0102a1e39ed105000501f50101b6b8f2d701adeedf97018af193850182a8d1f57c989fb558b0ddc952f6f9f94f83e5b940e880ad3ce8a69d39fa9fdd2ea5dbd72bb89ba738003501c5013401001b01c5011cbf010401080e0a04211110070202010103011005489bb0ca91e30ad1279d09860eb8d6c283c706c8a7a9d38904e89cebabed02988d8df18301a887eeddb558848faaeb2881efd9a518818fe8e30880aff8a107cc9885a307909cbdb302c48881e102b089bf9101c2b881877c989fb540e880ad1dbaf4c311d6c5f508d885bb049ad9e502afa4b36bdee1658c911ffdd11ebd911398970ca0e506b2dd02f49301dfa56fbb35951cc3210ad10a9109c10983038101e701a5694d372321150f0b07050301130e9f010301c9001d0101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_11Block66 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1217component_11Block65 (.cons rankEight1155Head1217component_11Block48 (.cons (rankEight1155Head1217component_11Block31 hcut03 hcut04) (.cons rankEight1155Head1217component_11Block30 (.cons rankEight1155Head1217component_11Block29 (.nil))))))))
      30 1605 0x1fd502000a9b26ed098602ef85fd82efa101dc9d97e88fc749b4b2cdafed45d5d993a287179cc8b18bad15d8afc8bc9b0df7c583ed9b09a5efe899e704d2c1d6cf89028e9ded98a701a291f4dbb154f78cafef26cdb495e11794ec8d8707dca484ad07a9f7bfc702b8d2bfed02a4819bdb01bbcb8cdb7ce1e4933ec3d9c91cb685e71186e9f108abf5e90487dca102a3a09167f8ed618adb1edb9b1ecf9712b6dd01a1000701cb01e5b102000601cb01871cc3260a9b06001901cb011fd402000604e701a726f9098601dea08084f2834a8ad5aca68146a7c9a8fec317b7ede2ffc115f1eeb1c4a70e87f58899a709b0e6959da304d7fcadb38d0290dbb7c5e301a3d0baf6d555daf499cb26fae3aec517b088b5c307e5adbcc107b2c5e28302bbc1f68102a6d8b1e701bda7c6e76a000501ce018d97cd1cd7b9a3119aef9508b5dced048cbf8502a5f6b568f38161fce71effa71ecf9712ccb126000701ce01e8d502000601ce01c31cc3250aa706001a01ce01e5010100001ed502000aa926fb098601decb91b4ad8d4a9985e6e4af46b59c81f8cd17bcb480d2ef15f68e98b0a90e8ad2b3cba909b2cf9cdded04d8f0e6c3e3029190aecdad01a3f09bfb9b55ebc5c0c52782ab9dab17b4cd91cd07e6ef85ef07b3fdbd8d02bbff94af02a791cae901bdcca5e974000501ce0199b7a31cdd81ed119e9adb08b7ae83048da4eb02a6afbb6987af628fe91f85a91ecf9712cfff26000701ce01e99b02000601ce01cd1cc3250aa906001a01ce01d4010200001ea102000aaf2781098601dfccc5c2deab4ac497969fb946de948ce6eb17ca86d9ccf91682edccf4af0e92eab5e1af09b88ab39fcb04dbce91f5e50292af93e48b01a4cfbf88ed569db9b5b3279982e9dd17c29ba5eb07ebb3e1f907b8a4ceab02bdb6efb902a8bd95ef01bebac2ef7ce1e4933fbe96a51ceddbcb11a89dad08bca1c5048fd69d02a7dacd69c4b962c8ef1f97af1ecf9712dae9019f000701d101eaed02000501d10133eb1cc3250aaf07001901d1011ea001020000000ad127a3098601e5a9ece9cad54cb8cef8c3c748c691f5829543e19ee3e1f31897b0d1d68716cb8aa1a0d10ec19d97b3d138000701d101eb89dd919b0299b2fbe4f501a8ebb0d69352cd8bf5fb2899c8c5a316c3c988f308858ec18707d0d7dad502c5c7f3c702b089bf9101c3ab929174c3e0a53ce8a69d1dccadb510cafee508d885bb049d98e302afa4b36c9ec7658c911ffdd11ecf9713989764000701d101f49301d5e368cb35951cc3260ad10e001901d1011c9902000601d101d727a9098601e6aba0f7fbf34ce3e0a7fed148ef89fff0b34487bd81ae8518a583aad09116d7e9d5e4d70ec9b599c9d730000701d101ede788c39d029ad1e0fbd301a9cad3e3e552fbda9cbd28b0a091d516d0a49f850889d39d9107d4feebf302c6ffced102b1b58a9701c499af9739000501d1018aceeb1ddd879310d4ace308dcf8fd049fca9502b0cfc56cdbd165c597208fd71ecf9713a38126000701d101f5e502000601d101b31cc3260ad706001a01d101ef01000601d101dd27af098601e7acd586ad914d8ef1d7b9db4998828aded144addb9efa9718b2d683ca9b16e4c98aa8dd0ed1cd9bdfdd30000701d101f0c4b3f59f029bf0c692b101aaa9f6f1b753aaa8c2ff28c6f7de8716dcffb597088e97f99b07d9a5fd9102c8b7a9db02b2e0d59d01c587cc9d39000501d101acf7b91dede0f110dddae108e1ecbf04a1fbc702b1fad76d98db65fe9d20a1dd1ecf9713adeb26000701d101f7b702000601d101d11cc3260add06001a01d101c701010000000ae527b7098601e8d99ac499b94dc8b3c1b39349cecceec6f944e0d8f18aaf18c4eefa97d316f5c8a5d8e50edcc2c9a7e509a29dd998d304f49698b7f7029dc4a2b0d901aba8fb83cf53e8bbcbd728e597999f16edf8fdaf08949e9ed307df84e9b902caaca39302b4c5b9a501c69ac8a57ce1e4933ddad8a11e84839910ea988908e8b19704a592df02b3deef6dea9366caa520b9e51ecf9713bca30ca0e5068feb02f9cf01d5e36ffd35f91cc3260ae50a9709c10983038101e701a5694d372321150f0b07050301131b93010100001aa70207040c02220e0f18051c18090107050310051aa1020719061103030102050b62341a120401100504000019ef020b1f0617011602170117011802040a020601120519eb0203029e00390101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1217component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1217component_11Block66 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(1319,1,false)] 1321 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false)] 1321 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false)] 1285 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1217component_11_closed hcut01 hcut02 hcut03 hcut04)
