import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
  private theorem fangEightIntervalAt467component_01Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨509,1,false⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 339 0x3d1e01cb020103000501be0101000004b9020107000e02c80104c902011c5a04071907301336050101010e12000501a401080401010101052b010900065c01100801050102160504bb0a0007018d01020111680303123f41080404120d000501a20104010005018d0101010200066d010b090f0908020204020203180106021e10000501ce010c0101011f0151070103020101110867100c01041e0504ad020d050c540805010111080672020c0101100504a3020d000004c3020432000531015801274d33010c0504c10202050d0005030101010203790401022f0a07312e2101160504bb020302010101030103020121070a2c0301100504b9021808040201230f040403020101040c0b02010102140504b3020102040420461624014d290903010e0504ad020b000004b7024b02050102040501150c1804010101060408020204050102180504b302037900130101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block1 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨509,1,false⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 865 0x950010409010204030104070a121401810806013048740301011618000d4b010320010e01820f21572420040405280e1000145001052001cd020809010208080301ba2b0407018f080d110c10050217000504990101000004bb021501ad020201290601019d0704090305030103011205021d000701010a02e701e30100062c01010f2402040403020e01070801120504df0208010815000604940120503049171d04100504d9020c000509010904105308040201011d631d020101140504d7020c180f4f0f010110010e013828110c04100504d1021d06022c00060496010906060b0908080700053d011c020101011a0504cb0226020d13030204060208020213010b05100504c10202040202010111014f070a0e7b0609080f01123200070386010703ce016a010709040101710e112c050c00050386010420450f04040501011f01601001040403010301140504b302011a0749080602060b077807010b0428000603800102190310105f1e0338390a0203010e000501e201210806130e0203040804040402110703010202021405049d021900001c000502fa010502010404010107000702fa01190c06040101180c0102020b000501d901190309050402022a0000000a0803060634761b01844e130605010e1b000a02f401cb0201091002055e0121381a2e010c0504c10204341003251803403e023b060c0504bb0208074c1410104917150407010c0504b90205010204244c0c040501204e240c0301100504b30208040101011f0101500107010357000556010f0804023d24180107011c0504ad027a090101401f120e1e23110803050e0504a3020d000004c5020302032b000601930106170201580103020120016009080b03021a0504c1020502010301020201020120000879010f1f020401010204071906021e0504bb020602020201010202011108046001010120202f0d2401160504b9020203110c035c031e3313162202040e0504b3021104071f0149373030040d0a02020101100504ad020b00006401030103025d00090a0103010005010107050105170102260b040103010501040304010403010203010102010101011f060204030101014200000003050202030607020201981d090260602b36000501010116020009240104b9020204070f5c0e040201113f3009080b030101120504b302031b00130101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block2 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨509,1,false⟩],511,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block0 (.cons fangEightIntervalAt467component_01Block1 (.nil)))
      15 298 0x4e30200052601cd025804020101230c0115040806020f000520010910120203050006260104c70201000004bb02140b070c000553010601e90104073029180e060407011805020d000c0101091a01391101018f011d01a311081304010c0f000b30010a0d010107010102080008019a010203301b020409010203051309070e00052e010424050204000701a001af0208020400080f010801010204241501020501020901020701041200076c01060102030128050208000669011c010005260104030103040005160102030200052a013a0302010407010406010103010301141301030105012c0000000602030204022000060f0103010005010106050101010102010201014307020306040e00060101012509010101320700090d0104ad02010400150101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨503,1,false⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 619 0x4d3021c0702040a02040301020d000603d0015a0725040602160700135f0123060301020201063b0c040b000603f601190d030104010600125f010a018d01d3020203070104030201012f018a04032d01ab0c03020305140502000004cb1f00050601c10201000004bb0222010701020702010205010217132a08040202022607020101011a0504b9020300002a001003e301060605019f1a020202011761294306060110000000011703020118177517040185610b010e25000903ae0104d102040d0206000601ee016011770801070103010301140504cb020d050102041500067401150b020609080303012001160504c1020204040c0f080908080713010104070120000502a20105010204020201011c05490c0404021a06710c0514000502a2011a29030408020204040e090102020201010412000502a20113040101010120060f04030201110f02100504ad020905010102011b000601f001381005010101120504a3020f0c000601f60104cb02080400057c01140c014c0d040101011e02381930140504c1021302051600063401140818080401010117010302020101180504bb02040201030102020301021e00064101032006030005390104010102020202021109010301010301280504b902071d03490c04071f0120280a2e010e0504b3020a01030102010103010101330005030102010101110a05050408040403010101110801050102260504ad020b000004bf02011f0155040606140631300d03080504100504bb02020602030101013d000512011c04710c03383910140504b9020101010101110e01400b0e071f4d14110f01120504b302070000010700812b000f0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block4 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨503,1,true⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1155 0x4ed020a0202020402020a000507c901556009024e01c6010c140a00053601d5020103000506940101000004c302120700052c010702010205020600050c011b12041803020701040302010121060208220502000004bd020b08091c0005030106089201301305100601081e0b011805020d000b01010a31010402040202031f7b22033101902408030101120000001f090202012f018f010101b709141b020e27000a06dc01eb02080f022140101020621b02020c0504e902080415000504da01090402015d02120804034029100701160504e5020815000903ac01030100055101200704020301010102040501120c0301200504df020602040403110e01590601110f202f1111080602140504d9022e000502f301076c0107085d03203c06390204160504d7020b02020103020116000a05960118070105040502010709000702f40121220504d1020402060204180f050408080302010110030501030104161d000501f0010502cb010535010602bd01230f060300062b01140a02041e0504c102280a000c02f001030d07010301020308040201040101010111000505c101100b02000501d3012a0504bb0206020408000501ec010e5803080c634001100504b902060f114a08040402020221421e1c0401101e0006028401020402011258080e031006404504100504ad020c0405012047090e0201110f30302001100504a3020204012b00051d010201190463110f7108081205049d021d000004d30207160005310103010101210c0f020310010e0101140504d1020e0302020201820150151b1c0301010e0504cb2600072101050102042709010304020a00056801110201070502021c0504c1020c02010301020213000503cf01060186011a0209030006240105038f010404021604050201280504bb0214020f00070601030102000c028d01250408080400060191010705010102260504b902020202021f05020404040c020a080a021a000501ca01b3010005018b0109570404180e017507050e0504ad024804021200062601010102022d05060208000601b40110010807011c0504a30211000004cd02270301020302010218000601af0101041c13020202070006018b011704010104200504cb021d06020406010c061f06020202020109080b02010101160504c1020d600101030e0c700e0203010c32000601a30107110f5e0101190601511f0207060101120504b90201011c0403511e71031504050c22000501a9011d025204040403194c2b04010403010301120504ad020d00000a05010404030102210005050102010009010101131e1f06020600050701180f0301030101012a00000001090a0306092c02f9080302010c1a000a018d01c10202011a0601710806013f1e08010a010701030401140504bb020204062a0c040101020201100302040101020301140504b9020e040101120b045b020201110f4f2a08100504b30207000073020a01010401010301020101161b1f060501020101011f060701041c000000130c030201010203055602030302120103090606050116018300091e0104bb021022611d33400106050103010c0504b902031500150101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block5 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨503,1,false⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block3 (.nil))
      12 143 0x4d3020602040804040402010b22020101b00d01932d04120502000004cb1e00050601c10201000004bb0204020404020d00070301010102033019080c010101200801020103021e0504b9020318000e01011b0a01b70201030006300104b5023020150402020f050101020403050e0504b30204020119560905035017021720010e0504ad02052a00110101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block6 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨503,1,true⟩,⟨509,1,true⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1781 0x507d801ff0207030102060006048c010a03b2010e1002021102040713020408200504f702231200050a910112080f080202040700050a950101070405160504eb020204070c0d06431b0201190601600a0f0701120504e91f000c09c6010f14020701070c010101100c0201021a0504e502042003510f1001083f3d020207010e0504df02022800071301060bd201050f02040705000504c6010506b9010101000507bb010e01012604000503f4010504020501010104061d1910040810100504d702010101120e4111082004450e101d030124000506d001460b090323021e0f0108040202010e0504cb02050215000a0781010e0202000508ab010a5701070808030204030104260504c102110b01011f015d02120c03601c050e1d000508da010402060204264e24050a38240f0610101000060a9e010906ae010502cb010d03100300050e010904bc010301000501d50104280504b30500050980010807fc0158040413010804036011080403011a0504ad0204040402120959080201011278080709100504a327000603f701120e04034910273c12100220010d0005049201010102000702ab010603a201080c540a0201010160192403011c0522000004fd0209060204062060120e014e2a04050e0504f70202030302040601110c60143f48010701100504eb02063e0015730129060204040007048d01160408240504e90228040a00060192010601b1011d030801030201020302010b00060b0102040701040306000504cf012a0504e5024f0302080006029e012804080d0205000602ce01054801df021403000901c301030100066501051f011d02040204060204020202010c0005028f0101280504d902030203010102020103100e5112000503e0011d047d0304000604d8010a03020005078301030100051f013802020203030d090301020b000503b001d1020403000504b9010806c701074f01340304020201050408090008018b01260504cb02010302011a060149082f38111710090403011218000506880106010005038801231e39073f013907102d04120504bb020f01010302150008059d01230704040205000706f801011008030400055101220504b9021302020409000601cb01090517040804041c04060a00051b01b3020a0d020306000605ca01022d14110202040302010101160504ad02020113000901dc01191802020105000804b40120021a0504a3020d080c1c07090806020202120108050101021205049d02211f000705ad01e502080404000505cd010303071a0f0e030504090007028f01df020a0404066d0a035b41080a0504d902240c08040201201206040203020702060a02030114260005028201066c01120361040661021d22100504d102050310000703ae011f4a040b040201217d0301140c000503d0010510020101023a0301020220020d00050296010d040602043a02040301010111010107030201021400050296012601030102040101020404032012010204071813000703a9011a0504b9022001070103020120040d080402010110020517000501cf0104180504b302020201011a064a08080402011e02430117052001140504ad020d08030102011a07590601130c01303907010f01140504a30217000004dd02070540000702fc015f0c1401303009080e0101140504d90208020202030b0c0915040501010302040721000501fc01160504d70208060005120105010200050101020e0602040b02010301020b000501a8010405010111020204040301280504d102020101110f4a1401124f1012020d0c0420000501ba01060204051b0751050703127e01100e0504c1020b02021600056a011e540b0301203019171c040b000502b801072a010a130451080204740d21100504b9020e040101120f510d0101110d6b080c04100504b3020525000601b00166030807040101011e0239281804010301180504ad0213000019000502c101010602000501ed01095101020130301f0203010800073c012401000802c201d102061a065a02020f050867100107040401100504cb020a0119000633011e040f0a04012001100504c102020301020212000958010d561c514c010202160504bb020d020105020102010102031b0a04081c000540010121160504b90206020301030201011f015108020213010f710808140504b3020b00000107008104cb020e0101062e00050101060f012d04040404010118040900050101011e0504c10500053d01180f5b010102010c0508076010080801140504bb0202010201020301030101014129020e030201413e021e1f04180504b90207000004c3020205010204042002015904021e02411917010a06140504c1021601020101011d025e031c0103302130100504000019010b0501030133250608180a020202030101011400000001b905275f3e040807150501010c018c00090d0104c1020104001d0101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block7 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨503,1,false⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block6 (.nil))
      18 147 0x1c7b0104020204040315018c180619607503011011001675011410040201260901017701100401010122019b0419170116180020730105810200050601ff0100050601e50100050601df0100051c01d302080803297d1a01994710010a0504d10203000004cb1700050601c50201000004c3020807250401018b090101250a5554010309040601011405022000210101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block8 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨503,1,false⟩],511,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block5 (.cons fangEightIntervalAt467component_01Block4 (.nil)))
      15 186 0x4ed020602040404010102040302012e0201791411200258383001181c00137501018d010101140517210a0101010106260203011214000779010602040804040f2801810a0201013001b10b02130018780104ed02000830010201000547019f021d0219180190210f010b00062b01d50100050601cf0201000004c3020404030201020402020301030201011e12770401a11c49160502000004bd02070c04082b00050101011918018f61602904041205020d001b0101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block9 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩],505,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block2 (.nil))
      17 333 0x92a013002010203010600052e01114305050101062b01140a00153601070103010204090102090006310102010102021c12032108020101032907012005020015000a01eb01bb0201000004b502090102080402010101012a04030185040402191701ae0804070118050225000a01e2010107008104bb02040201010f12500b02020101a10c0504b90217030102050102040202020111010e170402020110070102010202021c0504b3020f040201110e550901010120600908070103044d000601840102204a10040201501c1409080f010e0504a3020900002105180005020103010102010301020301030102013f0f010604030101010124060501012400000016020402010202030201010102020202010102010232130c04020a01180c060720420009260104b3020403020101190601540b01110e01400b1e080f01140504ad02031d00190101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block10 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨499,1,false⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 657 0x4d9020402020402020201300a0d0604020204042f0302141800224301085901d902160107020201020302010202012a062b020101250c01160504d70203000004d1020124000503bc0101010005049a010101001204c4010604022b06711e0130600c2430010e0f000704a30104d7021f0801020102051e1405041602030108100504d1020719000701870111080402510804010101017821040301180504cb021d1600052d01031c0605080602072009000601d9011301000503bc01040101210501030806020202030504080601031300052a011e0504bb02011a06520c0201110e31161109020e0804051218000501d50105040201050101010209000614011801020102030804020105020103010110000501ea0101260504b30211030102010101110c03510e2130121e180302020101160504ad0244020103012600056a01020406130102040704020103010204010102040403050202080a0204260504a30211000004cf020c0b02041a051d0406010504330005019201cb020a11040b59060105031741201e010101101300057d01020101060c0a5509061a3f38090701100504bb021d02030101011a00056f010212021808080107000501a90116040303021c0504b90203020301030201011f01470a0a02020111672504140504b30202020c060c02520c020158271c020301100504ad020d000004c5020201010101204d060b631f0a08100e0504c1020101021d5604070718013c241b01010201620006510102020101020101120f5b0201011a07203f011908140504b91800072101120b4f010c0103010101060c4d222001160504b30209000004bf02080301010101011f5e2033141e0f07040401120504bb0205010204760109180f521a0c08010e0504b902054600150101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block11 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨499,1,false⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 1113 0x94e01080100050784010409010202020607000606a5010747040c01012d01041c0a00294601f30100052201db02020a020808031118019004031601aa2403020602120502000004d31d00050601c90201000004c1020109000b01010a039e01f1020201030502023327020101010c0504eb02020601030201207e3312161a0e010e0504e90201070101012b0006730114020155040006018a0171101907011a0504e5020a000602da0126080408051f01030e0504df020504020221421b02213828020e01070103010301140504d90206200149050b0402016d13100c050e0504d7020201011e02521f010807381e0c170701100504d102020e085100070381010a060200050601100804020101090807040201021e0e0005048501030202000703d0011f430f080501011d0320320d1e040e0005059e011301000703d0011851080d0101116f1908120504bb02150c150e100104040903040805071d000505c701b90206030008029501070b5808080601203818210f01160504b302010a020201071e030108020204040c08070724000702bb01060c0803020101150b1d1b0502020e000502bb0108040406061a16040501010b0a03010403011205049d021f00000804060404033001850601040e200248483001120000001c32000501b2010101013001720910132101543c2a05021611000904f70104d9020804000502f9011906600119040239280b060704010e0005018f01d70217070400065101200318020316020401020a00051901d1020b05050206000701d101031e110903031f070005018701cb020202031904024a10040201195522080103051215000502f3010401000602a0010803940111030c050408020203090007018b01150301060101260504bb02140402020203200302040701060402020d050804030121000502ed0111110805530e031e3c2420010c0504b30215040202040636041900052e01050408040a0101140504ad0210031d0349080c02016011052a010e0504a30213000004d3024c090328000501980101061802190302011e04120504d1021f040201010215000701b201110f170204160204050102180504cb0203020102042709080602190703050e0504c122000501b6010b0e0548146740010c0504bb0202740804031904630e0b0402011a0007028c01097f01061a0a01040006019a0101010401010500057901060d02000618010101280504b30208010101030101010302110007160108040200060b010b010008390103010302011e03012a0504ad020f000004c702020515000a0101017c02011208060171070801180504c1020c02010301020501020402010201210a03040202040501010907010b01010102200504bb020d010105010101020101020303051008110807150408160504b9020804030201040e6b010319473c010301100504b30209670006380104c1021b020602040601200f090401010104020402060d0102160504bb020101011d5c06051b01421e1c04010e0504b902050000010700813800150101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block12 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨499,1,true⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 2098 0x58902018b0203301d060206020102061b080107100505870203000005850206022100050cc201020702010207010508000509c1011b020119050701070201190b080d00055201260502000004eb0700050601e30100050601d70100050601d10100050601cb02010300050fb9010101001c01010608a201058702020105000a0ee0010d0691010907060300080ef90105011206040203012c05058302080e000507cb0119055e0201120c0330300418040114050581021614000509ca01020100070c8801211107040400060dcf0102060c0201011e0504f702080c000502d1011e47080e025f380d08000504b00108080803000504e4011d04050405030b02010109180c000504b0014d02010304000609ef010323040107080202031d0202160504e5020201011f0151080402011d03510f021007040301250005099d01020303030006069101120f51080402050d0f5e120d04160504d911000507f1010515010a250e021904020102120504d70d000505c9010c049b010604d70110050301030500067b010301020204260504d1020203030d00062c011d03490808040311083f390803040e000604ae0117071e5b040c0d5416210a0504c1020c0702020402020201022304030401060420000603830101180504bb022701030900050601080bff010509c001100203040605000861010804f6012a01000506d001070202040403172008000603b001190403010114060005099701010402000609dd01110a62031907601c03010a00060488010b02010106134a090d04021f023f4101100504a3021001030201020302011e000707f4012604050304000602a0010503fc010403022205049d020801070b000601d6016a04040704000503c601133c282116052600000b0301050104070104060803121c21040204020203042a03180000000705010502010227070264150c0601020201db0c080201163d00090b810105830203000507d501060aa3010b1511010502010108000609e3010910081c050581020407231d390403720b023f030c0504f70202041b05490e09072071040407010e0504eb022c000607d30143160105010a1640201d010b000607d101e90218100402012105040802090201010907010b0302140504e502040203031f0009058601200302040802020301010202011f031c0504df0206020405130f510f0a164c12021122000507d101d901000529010401000701010639011115040302010110030204030203200504d70210020216000607df010f130b0f030206000503d3010f01160504d1020102050a000705a001100f4a07010704020101025c4201180504cb021b031904631d03382a0c0205040421000501cf01c1021d1009641013631a03010a0504bb020608030102031901840101830a0504b9020b0101012c15310a020340231c01102803020202140504b3020203023e000502e80102320f310507037905330f010c000502d001190403010205000604f9010a100703000504cd01011804030005068d01a302490701070103020101021b01010a0711000501f9010101130204081a05049d02230c000704df01eb02071d620d0d060160120d01010c0504e9020e077d03070a2f401d0101020c0504e502230203102102020404020a0e04023200055001df020b02060206000503870111120906040404021c09000501ba01d902110203116e030e010e013c330a080e0504d70206011f4634560110150c0a2000050486010702040621510e0c060f401e1f0301100504cb0205050417000601de0105049a011d0101011f021407000502b5010601ca011907420e010827304d0202120504bb020402020407110f120601021b000714010503a801b9020701010106000601f1011c010349080107040101120c0369080c03011c0504b302110519000502bd011c0805080d01010504080a0204140504ad020607010216000624011f451702031f01303009080c01010e00055b01a3021b000004e3021f0107010c0006190121190302010a08080305140504df020f06020313000703f40104250606040501011c020a000601b001d9020804020501070005010102010c210404040401010111070701011a0504d7020c0f02031014010c080621010c0504d1024d0602040401010a170902060b0201110b0203013a000501e3010c040101010506000929010302040305040207000703e201120b020102220504c1020906020d000802ed0105019a01201504020201010f0209000501ec011e0504bb020a01020109000602f9010707161c0202010112070601010d000601cf0111040405010802170e090a000501de0101100804030101160504b30b000502c301030101010203010302011c050d040404020207010407010704030101200504ad021500000107008104d7022b000501f7011906015c010101120c651705010101140504d10208150005018501030914500c04031d333018020205140504cb020d060204050121090804040601030204020501040328000701a6011c0504c10202200201510804030c13451f0d010f01100504bb021a000601af0102016d050e01110e0130300d030801030401180504b902560202020103011005080a0504b3020d000004cf020c02050102023200064e010f2b0203000601a00104070107091a0504cb020f080404020a061111020204060110080702120504c1021206020120431d010b452c250c0504bb0201330006650103010200051001050d01120f0908040500054e01020101011a01020301260504b90209000004c902050201030102050102040301021a0a0a0203010204170c05182d00052f01110864030518333008080d02020e0504000004c702180802180005010101051a010f04060302012101140504c1020312001f0101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block13 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨499,1,false⟩],511,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block10 (.cons fangEightIntervalAt467component_01Block11 (.nil)))
      14 234 0x4f30200052c01db022403000501d80103010101040006460103302e0101030d100107030101041e0502000004d31500050601c90100054d01c1020100000500155101d9026d020402010108000a0501020100056301262d0204060120010b020102220504d70203000004d11600050601c50201000004bf020109000e01011a0a0104bb02010400065d010107008104bb0208010102020121550301030201160b3820250301140504b9020503040201011d035c020101050c080601382f180101160504b30205020101020101010101061902110602020201011a08160504ad02075700150101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block14 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨499,1,true⟩,⟨503,1,true⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 3087 0x502e5012b030277030b0802011a466031120e00080a9b01a50206020305000503e6016b060d02018111010c0201120505a1020103120005039301070db3014a0f040102019d030116050595020e0005048901032f02020404020112070202020d00052c01930206011168051c48200413030301010e05058d02470417000507f4011d0a0207080e13030405010101140505870227510108030d064828020c0f03010e21000504e0010610f201510a020102024e3e02080103051405058111000510a201110f51040404234f21090602100504f70202060402010104360402110902021f00050aa301eb020d020101010308000501b40106148a0117020203021506000507bc01050ece01e9024d0404000603c0012311010304000613ab0109070106040005058c01011c0504e5020b060204040319065c020319040338430204120504df0205130c0320320b031f01201d2331010e1107040531000511f6014b01000601f501040101210504080b0412070b000911f6010a020103030201214a0609060150301108060101140504d1020c235504090b10037b0203010c2600050fd3010201001501010501ca0101010205040206000812b2010503f10105040403013406000504c8010501030f0c035d20033813111f0d00055c01bb0207010b02012a080f071601030c0f000504d2010601000703d5016f01010c030947301009080b000609a1010601030300050e94011601510b02011a0501013828190404180504ad0208010102021109490f0e0120205b02041025000509bb01010102000803a2010609a4012004020103050005039201050e90010a0d0200066e01050487019d020504050304030800065c011f040303000607aa01211605048b02030700050e9f017e02170933191710100110050489023300000591020c02010319000505b5010b049d011c0301100804020112090006129401042405058d02170708000902810120020d0d02010316010302010218050587020210175906600b2e07020a050583020822000505ad01120857040b1a076011080701120505810211000506d601451c010119075e040905010b00050ed101f7020151010b22013012141a0c050c0504eb02050304160005029b016f020d40401d02020800050b85010502ea0105024c050d011a074029160b000510ab01e502041808045408075c0639020201010e0504df022245010c0c02010e123f11102100070882014e0102030400074801021c0511080402011003020301030202011c0504d70211010701031b00050286011907020300050d90010610d9010401000604e9010b05e3010903d301150202030805000563010501a601050bbe010504b401082e0504cb021304040422010c000503b0010402030f0604040301140a00060d9601027606020202123f260a10110c000504cf01140508020400060882010c0b010304000605e5010c02020104000504cf010201020300080289010904e50102110a050402060008029601071302000608d2012a0504b3020706000506ce013d0329080f403108063901030c000504a001ad0100051f010504dc011a040252080601110f6d030107010304011a0504a30202040119000509c20106230108074e030d01204131101805049d0202021100090101090487010e0149080805011a0402017d030122052a00000708040402040401022b04017a11052b04015a36250c1600000014080906020228330301010714150101103e0009079501058d021e03052913021b0401010a05058702030403020121031502020201130a030210050583021828000d0ac1011e0f0201020306000606e00101020e0904000601ae012405058102160103010900050ab401270906020404050111010d0102160504f7020339073f1a07110e126c1c0304010e0504eb020126000d0aa7011a06020304080607000503ac011d051c0504e902420b0804271e020903050c040c0504e502060204180e0151081602531c18042600052a01df021e450f080401011e024e24070401030110130005038d01060d14430d010c02213030190c000608f901d7021701010606000701a2012f020404020203050409000709b5010606a0010603f601070d0a0909080805010110010b030e0005028301cb02140300050b870153050404025124240108100504c10207040201011d5c062130161912100e0504bb022208050204270009019b012118050c080602020204180504b9020107040201061802015f0119043340030504010423000506a40101030103000505010708990105340111060202020c0802020403030101220f000506920104030102020500060495010502870109080202040601130209000602d301200504a3020806050510075106284140010c05049d0227000004f3020802021f000903f2010505850111020d080405000607930101030401200504eb020c04020105020f000601a801211108020202190402010101180504e902245f167505110d03080504e50248050621000602f801030d1c08040407110b04010b0005038b010504b301014702373e1e0420010e0504d9020e0005038b0152080402011905026b0e040b000507d501d7020c0503050007078001510c02120f302c0d080404040c0005068901d1020b0104000708c801110f40110b0201011f61110b000b0893010601010105010307000501a001110f191c0400076e01c10204020301010102030a000501ef01210a03040404020201010604080b051c0504bb020a19064109080f194c1b20010c0504b9021302040129000504b501012009080b0206000503b201040301040403020101010a000505be01180202011d4310090601110804630312040312000503e001ad020b0201017f120b046004050808040301100504a3021d00000302030405010421000603c501250201930601c0180d0804160000001f0108030614000604ca01032d180d08020725010203160c000a02f001eb020301050201030102021d130c02021210100504e9020b0206020407021e1520000603dc010b11030201140504e502050a01070e0007029d012f030a02060d010e02140504df02180402010513000803c7012009030104040405011a0a000603c501d9020b03000501ea010a1f08040202020203020f0c0202140504d70202060204042349040309040201602019040425000502a50108042007510b030b070f3f0d1410011010110006058a010204020203200a0a08000604e20111010b030101160504c1021702040e000805c3010c0f1d0201010115040701160504bb020602041300056c011010490804040202020120404001160504b90205010301020309170d040404041c02220005028701140504b304000702e90149081255270119020204100504ad021900000b0104010104050b257f060a30554e1b0202120000001205052b000509010603010101030600050101050483011817160201250b012009000a03a601df020c08040201204d12011208063f22110205040401140504d9020d061d000a01a4011e0419021a0202020301160504d70203050102040501120e4d11020170140d0f01120504d1020202140c024515650b2704040103040136000503b5011004020105010107000703b301040c16030005010104031c0504000503b501080205010204040221130a000602a0010101100804010301180504bb02030901010104010115000702f801340104040c08040406090005028a01b9020703020102020109000501ae010101231c012906020b020141401e120804051e0504b3021100000107008104d9020422000501fe01235a265821080c0504d702010302011e02015f1208056b01070f01100504d1020403110c02016017026710010f010e0504cb0205072019431528180f75030103050e0504c1020d0408040201031e05040808061904010301120504bb0201190403510f0f020843240902060b030101120504b9020d0000210604040102010405010501020101010e061c1f06020429060401021c0000000c050105030101012f7b0e081d110230484602011401ac0009019b0104d1020501050005010102011d0201590402120c0338390804010101011a0504cb020406120c025a06011108470c210407010305120504c1020305030103020101630d08010301010101190402012040110b0103011c0506000004cf0255020402030c13011c01010104060810100504cb020f020101036d000503010101020303012d06020202030c0c07021a0504c102051600210101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block15 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨499,1,false⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block14 (.nil))
      20 356 0x5a7020e040202020201010101012f018c0202011a752f2b0701161b001001cd010402040a020408030201015f450d08511601882a0604051618000d01d6010304070302040b0700054201782523014a4829040301160b000701dc01090c040b0201012d691b0c0101012d0201300190011416000d01e10104010005019b010604010101012d010301810e01c12108030103011815002a01e50105a7020e150129019601851e08151b12050c0505a502030000059302010000058f0207020501020603010101050102030101010202311b0207010802011d08080301204300052a01f50100054c01ed02640300064c010405010204040404180e0d25060203110c080902011c1600052201e1020d06020401050204040402020330130a040404071107050806061a1d00052c01d90201000004d3020802010205010209010208040302012911080a0208040601120f030506021e0502000004d102012f00250101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block16 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨499,1,false⟩],505,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block13 (.cons fangEightIntervalAt467component_01Block12 (.nil)))
      20 205 0x589022504020102010203020c000544010201300d140a01020121080701011c0f000a018f012917018904325d18100f2e0a0c0013019201210401010204010102010102032c1904080a010101011a08080106011c1d0035018801058902060501012f017a06010e012f615906021005058702030000058502018b0a0706012d0301920c1a02070c0502000004eb3300050601e50100052301d9020f061002020202022d040a170a022e020301120504d70203000004d11e00050601cb0201000004c902010900250101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block17 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨499,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block16 (.cons fangEightIntervalAt467component_01Block15 (.nil)))
      21 176 0x5a702170204080804020b450306010210000543012c020201160505a502030000059302010000058f0208040201012f01720f080105019f24100f07050301142b00052601f50100054601ed024b03010701030800050101011f11210a02030326030201020d00062001e10202080408060103010101012a077c0d040230016034250701181b00051b01d90201000004d302170a040701bb266e21131911040c0502000004d102011e00270101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block18 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨491,1,false⟩],541,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 368 0x291401c70201000004bb020109000b01cf01c50270090408530f300603010a0504c1020e0201010416000a26011e0111010202030101090006170109120204220504bb0204020105020101021100050101010817120404030201030708101a0504b90204030201070b0c02015d02011d0241052b08040103012800054b0123490c04041f013b2d0a0a080c0504ad020b00000107008104bb020420024818011f013030170601010101100504b90208040101011a06015904010101050c0c024835010202160504b302054c000a0101091e011e030402010130200d0201110613010203011213000b20011019020101010600051c01035f010513080e01021405020c00076401b50202090102010102040101023601880230018a0b1e090c1405021b00063f0107010401010401010202010101012e0369021a060201012e0378430203011e00000004030203050105030101042107018a06270e01b40c01143900090d0104b302010400110101000100
      (by decide) ⟨270, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block19 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,false⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 889 0x193201c50100193201e50100050601dd0100050601d10100050601cb020103000506c6010101001606ff0104e30206760901213810140d0107100c0504df02020202027c2433191710090601010e0504d9020e0103010203022e000503e40102011b05110404020214040405031a0504d712000b02c20160020303000502c40130410b030101180504d1020e0b040302010a170908060402010119031c000501be01160504cb020101011905530c025f0702191d12000803ec010602041215130204130401070601010110000503ec01010c0402021c26110103040404010e0504b9020e0101010318000c04bc0109150111030206000604a301050580010201000501f101280504b3020606020422040149080f114b350701030401120504ad0207010203022100084a017f1e036010080103010301180504a30217000004db0218070119000503d0011d0201011003020208000703c7010a0a02000501d8010201200504d9020c0800077001073a01100714030005630106039d010603080f01220504d702060204030101010317074c110101011963042001140504d10202060226000601cd011108075902020101070b0e01384501010211000501c401040720470109080403403f220c0504c1021402010315000549010802d2010b01000547010a01020007580104010102040501011009030103012e0504bb02180201031d520e011f3d241507010202100504b90208022a000529010501020300054e011913020501020402020101081207011e0504b302180402010203011b0007028f010515120201050207000501f901011010011e0504ad0213000004cf021e010612000601ea01021b1b03000575010105040804040601011a0504cb022d08040c1a0111081505020404040e1d00056401020404010101030e0e5b03035c110b0821120504bb021217000667011f01451004061a073840010602140504b90211040501010f11510e01110e3d2410050309120504b3020b000004c902040503010302012051080402011f02430836120504c1020608040601110f5c543603080f010e0504bb0208030101015e00053f010101000b14010804020101030d010409000901010111050301030401300504b90207000004c302460103010202031a0005030101010203390401010114050402021a0504c1021704060123120202020201011105040501021205040000010700812e00170101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block20 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,true⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1500 0x4ff0200052c01e70212010205000504ca010702010207010407000502930130010f150802012e03011e0b00052701df0100050601d30100052101cd02080a02080a0101a004110901011b69600b0101120502000004c702011e00050af9010101001101010a03d801ff020603000502f301021a0601590612080403303011070801160504f70211030302010307250c04041a02040602100504eb02082b00054a0112040801025947221e021b04120504e910000505bb01190402431b02010716024129080e0e000507c901e5021904020203200504040404030102020803010810140504df0208011d000505f0011f015001070402012001492c040602160504d902030d0602011900050882010f1213020410080403010305160504d702091013000619010d131904140c060005058b01d102040202040202080008018f011701070142040b0f203839101a0504cb020808010302010119074009080e017107081d230007088f0116040201011709590403122e380d0c1010000506d7012c142804033b370d0120310701030e000506c201b902210c0101091a03040a000502900101011110011206000506d7010b01060104010101011e0215040302011e11000507b501ad02050204000701890109028c010703e801200601030105000601f201031c030107012a0504a302070101010110000505f3014514020202217008010304011605049d0221000008040608010101200508020101850a018f32092403011400000009063b651f010b3048390f111f010e3d000a069a01e50208040203030208000b02f8010e08040201110307000703d301040202220504df0204090203110d02401f01207907010e1700050286010501000606d40120110404040201030204080502030204180504d7024f0817000602af011c0d080806010908020204040301160504d10202030201020319000502dd012001490c040202021a075f1a08180504cb0212000603b7010701ff01051a01512f382602190404180504c102020512000505bb0103116004040403110c0201710e0101160504bb020103160007059c010403181d040202110304040404160504b9020613000501990118050349080c2360110c0301120d0005029a01031d020149080404041d3619380e0504ad021b1906015e01214c171006080c0504a3021700000107008104dd020d060204050101161c030407050407010b023f000501d301d902011d025e0e060a0441220f100c0504d70211092b0f02070701030404050c0504d1020904010403110f40201e024237040301100504cb020c023b000a2001091a0102011a0102030503010900080701093a01030504080701020204380504c1021206070402130009039d01401901030401140504bb0213010201030111000701f201063d0118040b03000503ad010203010203010302011a050102280504b902310404050101201804010101050d092100050c010501a901020501020105000502ca016c0804040401010918303010080404011a0504ad0213000004d3022102020101081915040202031007042a0005028f01140504d10208040801020a000602850164110f69080f01120504cb020e0160110c3b2803010a030804040e0504c1020440340c02014022130a19180b010401100504bb020b01020319074917192748090e020e0504b9020804010101012050010c010101020f0c03473901140504b3020d0000010103020102020101036d0005018601030100071301070203010501020101550a000605010401490c0606012e00000010050403030201050301015a0601480c06030101016060480c0105071c28000901ad0104cb020300053e010613010460031904033e2219040301140504c10209060204180e015f120c01620a0708020501120504bb02022c00070601030100050601020100060101011c0a010201010204010102040202010112040401010203012e0504b90207000004c5021d491a051102080181080504c1020103010203051a5e021e730801030104100504000004c30218156b1f3928050a0d0301010c0504c102035c001b0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block21 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨491,1,false⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block20 (.nil))
      16 153 0x5810200076e010501000a0101010b47122503010104140a00136e0107060204050101560602010105091a040201010114150028750104ff0200052201e70202040a02040d022d018408360101970110140104121700052f01df0100050601d30100052901cd020405040102040501030102240801880805010129674809070503011a0502000004c70201000004c502012c001d0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block22 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,true⟩,⟨509,1,true⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 2499 0x10700810595021308000608bd0112290202100c0600057a01120505930400050ecb0107195009180a3d390f010e05058d020705010105180102601d0330400805041005058702010314715e2f0d0102020a05058302443400070a98010504da0120020f04030102040b160118050581020907491202035030150202080c0504f7020a22000501cc010602ac010703a701180812010204040108000502ad01200504eb0206060007059101080402011937301206040104140d000504f701030302030103060005048501040902510805010111018c0202180504e5020a1300065a0120420a050c01022060110b0302140504df0203010215000505b7010c02400908080501011d030b0005069c01180504d9021006000609e7010904e80110100f02080202030306080404081e0504d7021414000704c301750406012030480103010a000710dd01020102000908c8011c05020708020204040a1106030d000510dd010a0201020205000801d4013801000701b501110100050dee01060d81011601000701ba010610820101250f0204000706cd01170100050bbb0102200504bb02020208000607d601020100060ad2011507041008010302010a080f011c0504b9020a13000808b9010602b1013105020008039f0106100407011e0504b3020a02060d000601e60121050c07030500070fe80101160504ad0201010209000502f901204c050e01712b07000603d901a30206020102010108000602e0010704ab010701000706b201070302000601a3010506cf0106078c010b08040407013405049d020b000508ed0104031910080202041007010b02010214052c0000059102130319000a07e1013607020c080706031405058d0201101152076a320703020a050587021f03030220000503b801141d0c030908020204050101011605058302050201030217000a058c01115f0504072071080403011a0505810207010313000a04c801070b9201141306010105000502e60107069a01f70205040201040102030a000675013d020101130203010305180504eb0257020202040409010404020103020e0504e9020204020407110807510f2038280f01010701030136000508cd01e50201020204071a060b0a0b000501ea01110b0401120504df021c01ab051051130d11080504d90244020103011c000702f2010a079c0127040203000502c5010404020118010302080005048f01d7020f03000602c60123020d0204000607d60113020407040006089c010413020202215f01021b01023f210e000506b601cb02020804000502950117096001203c2213080701120504c102040204020204050e6d07114e210d0f1f000609c401bb0207060402037d0506090e013e42010e11000608a6010501000502f001114f18030202011b056009080f01160504b3020807020b04070560021e033e42010e0504ad02020228000503aa010e020f5204000501c601670908080701160504a30202040d00060280010311600404020202710d030908101605049d0229000009010124077f112201a32d03010c2400070af50104f7021504071e020d04040406010c05020a04100504eb021d030101200d040e0102070807040102280005088601e90211110860070a070d02382a15060410000503bb01020602030005018c0164090f25013e331008000503bb011b01000504fc0108079a012504080404000607d2010908040301060101200504d9020804021c0601510a02021208073f39010301030121000503a5011205010304000a2d010905bc0115040410030104020109000606c101260504d1021406000a03bf010301010300090284010f07040605020107000708bf010201000803ad010701300504cb020808000601d10101010102030106000503f30120070200050680010504f3010d0305040205000506ba01280504c1023b01490503240a520f0e000601c8010502ef0104060109174907012f600a11020301100504b9020402020218000505a9011f07040804040302010e080202020203011a0504b30214040419000613010605d4011b020503030106000505b9010604eb012301220504ad06000604fc01071d0359071d020138190f0b011104140504a3021d000004ef02081b0005058b0127173b0701aa080f010e0504eb020402010512000504c001031d10010105010101020a000501b80104020408050302020103220504e90201020b135d01016d1410080404010e0504e5024f0c0202010505161108030201190504100504df020a271208110701070e0241000501fc01150202000503c001260305070402060006680105140504d70229040320050405030802020201050407010b0419000605c9010834510d0e090b3f120f10110c0d000505d501040214030c510c02011e400b1719080f000505d501480402010101030208000a05d5012d0404010105000801ce010d080403010301260504bb02110f19170106040203050c050a010e0504b90205010102010106140749080805011a4718210732000601f3010502b601010204020203041f06080803020111080711000503c401ad021b000004e302030803010c000603a20106015f011f012049080c0a000503d901df0235041f1117080b0607010c000501bb010c1a015904020112020a0201810c0504d7024713000603ed01030104021c0503030b0804031f0101160504d1020d02011f02431c01581b0d031a040e0504cb02050229000803f70121510703010101011a0403431d10090304011c0504c1020508050102040601152004022324000503a00104bb02040402120e014a070c140c0360110a010104120504b902020203100f440e080202032020241c0c050c2c000502d901b30213000004db0205011d5d05011e4a2a100a0504d90218081504060103060801030202020204100504d70206022e000501e701050180010201000702dc010b020602040b02010301020401010204140812000501d701012c0200050193010102140a04015f12080661031603030101120504cb020b1700077a0103020101250404040403010b000508010e0407030006480102220504c1021b01020716060302040808040201091302010101140504bb0203010202010c1403020407010c01010103060810140504b9020f000004d502020502020243000501bd011907590720400425080c0a000501b5010504d102030201020301020102011d0201070a01070402011d05160504cb024b2000053801042c0808010102010209080604020301160504c1021d060204030201011010050202080c0101120c04140508000004d30207043300051a010301010111230606011b020301140504d102090301020501020418090615040202010101100503010701180504cb020c06120e01570602050d4b1410090810100504c10207000004cd0201064c000a01010118081302042404140504cb02030e00210101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block23 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,false⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block22 (.nil))
      20 153 0x597020e112d1c0502180711010a050595020313000b7701110403020104020301010202010301020201170a0f1d040f280404011c1d000e6d01e50100116d01d501002a6d0105950201000005930800052301f902120a0208070201070f1b170e040601240805120504f70203000004f11e00050601e30100050601dd0100050601d70100050601d30201000004cd02010900250101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block24 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,true⟩,⟨503,1,true⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 3513 0x100f05030101260b01850a260a01603218161200051595010d05040305010507000505ea01480c06030201480c0303030255060302490c0603025e03012419000914fd0105b3020705181e02021402030105030c0505ab02081500056101061b59030201130d01401a161001140505a5020514000a19ee0103022f0103040600050586010e1002011a0505a1020105010119074217180c3f082d0c010310050595020204072049090c210130182503110e05059302113200054e01060487010519fa010617fa011303010304000711e001058d02020303020402026a0a0180091e04050e05058702220d08030102150d0102140305010a1810050583020107012f0007049101600801040101091006314c0516050581021100050df20127420f0f11470e2e0b09000710a60109020303040006049201710904030d6d1710120504eb020f010105011200070adb0112080f080202041008100a00050d970151040403000503c8010f0901070400050ead011b02020102160504e50218031d0201530606011d3b281f020e0504df021d0005068201190306015e016b36010e0504d9020d0121550103061d3c28090801070701100504d722000a3c01060ee001070d8d0106039c010504e9010802020301260504d1020d0110020807590b0d4e11310c1700050da70108120106129e011402040b0205000a169201051786010601a5010301000616910104740c01020f02083739080403010304011212000512d001010402000607d8017001010e213c0d1718090005179401b901000a01980125020302040806000621010f0202020404041c0504b30204080202040621130603010101100206040201012000070d8f011504070108072404090c030302040807080112000505a60145040403000702e3010719090806020202030504080601030f000509b4011e05049d04000602e3010606c40106079e013706020604080b02031a05048b02130202110005018c0107018801140f15040411020302030a000508f30102012005048902370000059f022803011000050593011a0a040402030e070402010314050595021f02020201112201070304210c050593021402010326000506e3010201000504f801030e0803000501db0110010403040206000509c3012205058d0204020103010a000706fe010506b7011c0d02010105000703a00113010b0203220505870204020320420a0706070917205f020e0505830210020101011d03451802011f01601801032e000604a001810100051501220401510404071e44310608100504f71000050b99010d0b0f51030a223012360405100504eb02061200056c0121420f0804011f020130163b120504e9021712000501ca010d1a021e20010c0504e502270402040f000606a101201106070101050103080404050101011000050fbd010804020007069a010701d1012109080a02010101100106040101030f000612a201060488012a080a030005220105040205010706000604e101050dc60108030103000556010504f4010901f00108089a0112070504220504d108000705830124020406020d01010b0a03010c0005039501cb01000604ea0107240d0e320a02033a06710e02120e00050f90010506e5010802e401320202030006019e01110302000502d2010301200504bb020d020204074029080c340f3f111e05090418000507eb010502ac0101010200053b0103490f070119073e3f0301160504b3021000060ed7010402011f01480920080738281108070f000607e901030701070404060120170a000569011e0103120504a3070005039a010201130e490804040303015f41011205049d020d040807010319000508c5010401040804000703d1010c0701101a052e0000059b02220b020102021c1a0401190206010e05059502740d321b1a0c090303010a050593020a2f00057501110e530d133e0600060cfa011205058d02250600050b890121020f0805010b0707030101030114050587021300050c8d011b01421706011d014220021b04120505830204090d1a08080607130502010c0505810248040201050229000802ea01041d05040602040700090dcf01040100056d01240504f70207020202050a000804a2011f1e02011a0701140504eb02040214010b03510d02020f0c02700e04100504e90202040302011a054406090c019408033000050a9e01e5020e01020102020109000505b2011d0311200704020101010a000503a001050302000803a401440901050208040369172001160d00060adc0101020303000901c6012a030201020306000606b401050b0200090a8c0103260504d7020e0804020105196211010c02013030050c0c031900060e810104020203010206000601af0112020101017f211c03020a000508e10109080d01211f01120702010103010e0f00050db4010201000502ed010601111e090103020108170102140504bb02050214000503da01115513180f30302001100a000503a801020100070cba012142110c1e03701001120504b302210a55080601021b03304d040c0504ad02170221000608df010a0aee012402040404020600050bdf011101070603220504a3020601010d000509b50107049201690311027a400304011805049d022d0f0006088e010581020a031d035d0102164c20170303020e0504f70201110701074e110120380b270f080e0504eb021304042c000608db012009080a010206000503cf01052e01e90205011e0345080c061e412c12040f000505d8010707f2010603041a050404070005019e01110c0302160504df02120e0202030e000802fc011c020111080402010109080f011a0e000508e0010101000705cc010806d601280402000503b801010d03050405000502c201220504d7020304040201010a161c020101031b13000705c5010b020402020404251209000606dc011005040602140504cb02040402020e0005028b016b130101641c0110200d020b0007079d010f04040405010b16030604040c0006029401070402020400056801bb020404140e3224040401010179074011080701120504b90204080402020319040360602801080428000508b101140504b30208010808000506ec010501013c02010c0d010202020c000506b501ad020d0403010207000605c601030c14110802020c0808060b000501ab01a3021f000004f9020c08040201215d010120611c01020101100504f702030f140d6159400305010a0504eb0202060204180e0154050719060138280d040b0302140504e902210302010110190801070203012253000502d301060204071b054303137730010c0504df020e010104010117000806af010507b801080702000602b0010604080b010202220504d9024f07010301020c170504040103040403021d000507c1010507cb01d70209020105000602aa01031010080d02020202030d0804070e000605d301440201020105000606c50120070b0206020406090801060c000504bd011c0504cb020a02204a080a02061a03304008010305100504c10204030101010466080402020401010119070181122e0005049d010e49080d0151320e0804050c0504b9021404020201145715027e1f020c0504b3021202020e10034019030103018009080a020301120504ad021d000005070501050401287b130a01c115030d05060112000000150a01280191040301da14030a60000906c90104eb0208040220017b45330b000604e0010e0504e902030703601e136f100103050601010e0504e50205020101021d000505ef011403530903011d01800301140504df021a040201012901070805011904010202100504d902050227000502a60104010203000501cb0119050b0404040406120f011a0504d7022106052104040404040101021f02010220000504cd010604ce0120015104040601110c02412709010709160504cb0201110f510905120b043e141f21000502c401c1022001040402020204181a0402021f0401100504bb020202110b074908080403190639282001100504b90203010203010101020335000602b601334a02013d03581910180504b3021700000107008104e5021302020103021e000801ee011a20050106040807050101021a0504df0202010104150006039501061d40200e0b075c0421140504d902040206120005010102120c02015f0118050184120504d702040311020d7745061e210a0504d1021506661503020e4330100804042c000603c20102110301030500057f01142702020110090302010101160504c10211000501fb0102020101125c040c02120c036010080801160504bb02010218000701ad0103010201200d08041f01030401160504b90211000004dd020d0301020201204f0e0101041c413e010101120504d902031d07590414020d4e1210010f010e0504d70223020101024700051d012011060402030907010803010301180504d102161400050c010101020007170105019b01011803020309050102030201030101010101160407012a0504cb02061c00074401010104060e050102040704010101020101020401010204060a0701020203010402022a0504c1020803010202640e4e5115130305010e050c000004db023d000910010601040908040b070005018c01050102040401011d030101200504d902018d09100d3f38020404010a0504d702020201010202031a045f011907601d04100504d1020305030103020101110c0201530504020101116f07180101180504cb023902020201130d0504080404030201041806120504c1020b000004d5020c120103010201011c20010101010a0701070801140504d102010301021903065a040320512f010e0504cb0205019c00250101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block25 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,true⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block24 (.nil))
      21 109 0x5b5020b010307290601018f17047234021319010101120502000005a11d000506019d0201000005810700050601f90100052201ed0208010306020404040601240c642b01101b656001140502000004e51d00050601df0100050601dd0201000004d502010900270101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block26 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,false⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block25 (.nil))
      21 106 0x5b5020202020201be010122019c03092007010e0502000005a11a000506019d0201000005810700050601f90100052201ed02040a0204040404337b060c032d0261480f010108140502000004e51d00050601df0100050601dd0201000004d502010900270101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block27 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨491,1,false⟩],505,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block21 (.cons fangEightIntervalAt467component_01Block18 (.cons fangEightIntervalAt467component_01Block19 (.cons fangEightIntervalAt467component_01Block23 (.nil)))))
      21 162 0x5970201010102040631720f0f3070361201030401120505950203000005931f00052701f90237040206020408221d19080701020202011a020d0701160504f70203000004f1020124000f4001d70100050601d50100052e01cd02010300245d0104e50200050601dd0100050601d10100050601cb0100050601c50201000004c3020a0404010102331908090102021d10010301120504c102032000250101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block28 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,true⟩,⟨499,1,true⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 4643 0x5c702020505000618b7018003201a462c1307000508b201c501000523be01026d0f0401012031123f0e0505bd0214021100050493011817040404050e0302030101040201160505b3020704020e551d611d050f0e020c0505ab02072600091b8a01082390010f090602010506000612b8010f01010c0103240505a50a000616e50120540804021f02301a2710100505a10240051a2c0201121f0f601f1a1c00050cca0195024213040501320d02190202040c0505931200061986010403420f0705030d103b450301120e000506cc0120420f070107110f203904031109071005058713000517d001010b5509080c02011f016009080d02011411000506cc010607e1010901b601130a02011105000705ab01051481010706010101260505810217020c000609c2011e0209080400060d8c010504080d02011807000514f70102011e530207062162080f07010e0e000506b6010803037e02021c3a1e0a210c0c000514fb01060bcb01074b016f020804433108071c1d06021a0504e50208061f025f1a0142150f130606020e2000051190010601000564010713d201171007180501060005028001d902030300080feb0106039a016e01000503ba01601108050105000718aa011402010204000501a9010701f6011d08020300080bb1010504d6010602220504d1020a050102030c000603b701061b090804000607830118010006159601051baa01190402020400070abb012302040804050006079f011d0301011a050005069a010401000611e70154010d01811806000613be01bb0202020400060eca01040415290203110d0201120b000510f3010a02130f014904040f1106093c24091701120504b31500057001071585010e4a080a02037f2108000615860145040806060201190705040b000515f8010a080b0201020600050c80010808050121500504061a04033f03290e0711000606b5010c26010713bc010a080603000601df01110b02042005048b02030a000601ee0109138301050302000813ef01040402000b0fe90110080c03012c0504890204080840062a08083206050a3d1b1910100503fd023f2000061a870105bb02090402010508000714af01140304120105060005470106148301101e0505b3024707000510bd0106011e090a040407090809040201140505ab02050101110c02014d0c06120d4022110c0301120505a529000513a901050101010400050dae0109060201030500061c010c08060402010201200505a10c00080be2010915cd012001050408010805010504080c041e0505950202080516000a0a92011e2e0c03020500053e01930204050400060ba6010a13ea010231020300060f80011a010202022005058d02060b0005019401116001070512014e210f0a0403010e00050ab201210404271904020c05010b0b000607cc010505bb01040319490f0c223f0c10060e030b050f000505bb011104040601200f02040801010307080d0201120504f7021902020119560a0402011f0130121e110d28000619ce01eb0209030008169f012001025d01011a075127010103030e000811e801080aff011d620120303f010801030a00070ac801020402000603d4010f6e613e04010e0504df0201070201010211000b14a4011b01000506eb0102010200061a9001080202020405000605f3010e130e0b071107040201020b00050ebb01040418080759060005049a010e0d43350404040700051a8a010902020300070be501040201022508020f2009000505d7010506c1012151040901126b04110a02040c000505d701060aa50105158d010e480a0c031d02611b01010301180504bb02080206040203110c540c0302661818040401120504b902050407012d000608a2010b1615040403100b0201020b00061598011401000f11f701140f0a0d040202110a010a000707f301050ada01020402000602ec01140f49080c01010110010c0241201d0f000509de01a3020c03000604af0118075604273f3a010303010b000505cb0108010102040709086a0203580e19180a1005048b0202040318000c13e6011b04011104040606040804040304011e050489023900006b060408030105010402240d022725000506f6011906060705180000000204020307020306030304012010101c02012d01020216000022000809f101a5020303000516ef01060faa015801000615bb017d0110090403011a0505a1020202020f00050798010d5902061a4324100108030514050595020b0813000516e8010c6003031c01202e2a04050b000504f3010661021b02011f4b0214021d01010e05058d02040340091018000502d401641507010e0505870201040120520e1b46150d0e010e020e050583020406214b060d0101110f30361629000510ec0105810206040007119701120858080202031f720b040b00060ca50108040200050296010a01aa0110070403100407010109000509e001eb0201060202060006089e011f0202000605cf011b020202160504e902090404224a08207b0507050201010e18000508fc01060100082e017d031f013822170e08000504d901df020c0204000909980106011004010b02070209000605d001060ed401200504d902120207000513e201250408010b01011002070402030d00050589010b098c0109029001220304080205000507f501110901030103240504d102130e0803020101320504011600050ba6010d0102010400051381010804020005049301081809090304030421100504c10204020202022342170502190403303f0e0202120504bb020901022800080bce0109089f011e0c030300060fa3010301020006139601020201280400050fb1010b0a1705070804040423010c0c000504f30102040601110f460b0a0101020158171121120504ad021600060ece01120d440e03010406011f3130100c0e0005148c01a3020604080c01013202010b000602cf010916021205049d020202040b00050a9d010605b7015a06120f7105000501f001180530000005a3021309000709f5010711fb0110020e1a0e1801160505a1020b08040210000a02830132060403000504dd010d0101011a05059502040a00060ba10131480403330d201f01281912050593020f714f220f01080204010a05058d021f00080bd00142170a1601050160190501021405058702040304140005129601050188010704080d01011b02041605058302110104110006180113130408040404060e0e0a0006048901030202000609ea010609e601050af8011d0305040807030101010a00060a9c01f7020602040007079801620f0404077a061104040303020d00050aa2011301000706af010a11061804020101150a0a00050ee901e90220010400050bf4011f01011001050005028b010b070b0104000607a0010701000b0dd701020149080820040102301938180504df02090213000703f4017207020300060bf20120401d020101180504d9020a030802010102234a0f07110f5811080a02031e000610b7010a06020201010600050a8a01601d23301019010601140504d1020202030412000560010603ef01380402010110010b05180504cb020f1103050363015c24090a0607011c000503fd01070ca501570802000603be01203113071610080401030a000603fd01050702040e0e5604061a067105040e00057301b90202040205000501c5011906520c0201156a120c0301140504b3020212000616010507c10102010b080105000f0793010604c2010a080d032a0504ad0208030201030f0c025204040402011c0185100504a3020e011906014009080f0910075e1b2d00050180019d022f000001010504012b01810a0a018f32310c1400070ee0010587021001060600060101050eb6010e1d020a0701070404011805058302081000060b8e011f015306010302124e3d01020214050581020402140007089601010f401d031953141108080b0005039b011304022345090f01022038280e0b0701100504eb02120b07101504080b0201120804040e0504e90202062a000505db0103100e05040602040404031e03140e000503b101040601031c01510a05206a0e0103050f000508f1010201020104000801de0103200d060205000504cd011007040201031c0700050bd501010100084601056d011b050a0f040123160800050bcf0107042601430e080719053a390a0204100504d11300060ab8010a03b5010805920127030102040106000505bd010601000503b201010402022c0504cb02130a0006069d01205a02164f1c2507000506b5011901000703b001031d050404000501b1010102020005690102011a0504bb0204060204071f451902011f3d1e0615000504c70105140504b902040108000601950101010103000621011d040703000703d40103010005019d01070808240504b302030102020c0005088d01120b0444150720382e1a01140504ad0207040113000508a60143100602020320710c04120504a30223000004ff02080402011a075a021d00051701080641220f0500050ac101f702010403050007058301110f500206040201120f3828020f0f011a0504eb020201031800070588010304031907090404020204180f01180504e9020714000806af010a2008080302010e03050404040d00050388010b08020204000502bc01620c0102206009080809000702ed01df02080300051d0171030801010121511f090701120504d902050113000605a901010101030008049a010815030908080601011c0504d70d000501c90101170e520e011101800e020e0504d1020e01010114000503ee01010100086e01040c11180305000505c00103021e03000506e301040404037504384c02011e120502020305120504c102150a02030d040b0d08062000060496010e0904020301160504bb02010905010f00063901031f017945320103040103050c000505ab014401000532010201000503010602f4010e030103010407040109000606d001040101020400050287011a082c0504b30205010201030c000501c0010102040401012807000772010710010b02010101200504ad021d000004f1021302060204090a140d08031e000601f1011002030408160504eb02270b00050401030202000903e10121021a0201011e01021a0504e9021001070103010201022011030104090f0404030322000503fa01e502050300077301057e01230a0103020204020109000603aa0103020102200504df02250101061b09010706020202130c0401101a000602ac01031904034937601009010201030d000603ec011004010101050600060591010520040504000879011802030101021e0504d10243010d000803f2010603d2010c01210602040501011008090c00050298010320430e0404020201010f7002210e0504c10207010316000701e7010149080704000502b0011108040340201c01041c0504bb022404040201020302011700062001200e010205050005048c01030204080601030204220504b902080f000502b7010201110e0149080a0203203c35080701160504b3021900000107008104eb02150208040202011f1e1c07010c0504e902030132000501e7017d04240d7f10010e0504e50203050202021100051a01610b0a0187180907000502e6010d060204290f040700066a01040a0704020204140504d90b00064801115a1101050f4d3f0101020b000501c0013c431d0c145c04030e100a000503e7010305020101050006200119064d04010704020112080730400804051c0504cb0245080204021b00090101011d040d0804030101010115040202041e0504c102031d0201430e2f3e0a0829080c0504bb020d030104032b00052a01040d28050101100b02020101160504b90215000004e302260f63041a740c01080504df0204010327000702e2011f017f52280401010101140b000502a30105019501090a6105055248030509000601ac01190a0d0260114f230e0a05010c0504d1021d0813000601b201010c050d0b08040407150408140504cb020412000901ae010202030f140204080707010d040404081a11000501ae0102120804035108040c0a0805383808040512050e000004e10202060204020302207a06381531012700053401df0244070202030108000601b90102031103230402010101100c04011a0504d90207020201021d5a071902053c40030101100504d72700052e01031108064d110311086719030302120504d10201070202020201011d044237073030100908120504cb02010301020501020406324008020202354507102102090302180504c1020d000004db021904030817011702020203210c0504d902020501020301030101011a066119030163110f01140504d7022c1c09100202031e01020a0504d10205020101020101010112020c01590403035b16280401160504cb020901a200290101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block29 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,true⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block28 (.nil))
      23 122 0x5c90200050601bd0100051f01a7020f040101012906018b052a016a45130302100502000005a502010000058902050508040602040301020203010101790b0102030202010101011a0505870203000005814500050601f30100050601eb0100050601e50100050601e30201000004db020109002b0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block30 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨491,1,false⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block29 (.nil))
      23 120 0x5c90200050601bd0100052101a70202070202010101013001ba065e0d2518011602120502000005a5020100000589026b02040604020402040201010217060e08210b020132160505870203000005814300050601f30100050601eb0100050601e50100050601e30201000004db020109002b0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block31 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨491,1,false⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block30 (.nil))
      23 116 0x5c90200050601bd0100052201a70208020802032d03018d031917018c041001180404120502000005a50201000005890208040808072e0279044301840c0e1e0401100505870203000005813f00050601f30100050601eb0100050601e50100050601e30201000004db020109002b0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block32 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨491,1,false⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block31 (.cons fangEightIntervalAt467component_01Block27 (.cons fangEightIntervalAt467component_01Block26 (.nil))))
      25 136 0x5b502140c01070700050a01220d0121080301010101120f0e0102180502000005a116000506019d0201000005830213080401010130017f0f01052b018a33030101120505810203000004f92500052001ed0207040401010e2301810803042901991e0d04100502000004e51b00050601df0100050601dd0201000004d7020109002f0101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block33 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨541,1,false⟩],543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 502 0x4cd021b06030102330182060701813d0319070f021016001063010802010300080a013016020007038d010808020202050c10080401020101220f00115201cd022c020109010308000501ea0102011a1611050707000502de0126040303021c0504cb02030b000b310106040a0204071701ae032f5f2214240801101200073a010a038401cb0100050601c10201000004bb02120102090102080f000502ac012709250202100f0c0709000520011a050203000e02dc010107008104cb02050301020b0006019b011704035c02011a0639281c010301180504c1021109065508010101112f301005100b01100504bb02080311030b015d0201050c040b7c0302100504b9021a3e0008018d012105040206090501100c05140504b30210000572010302010204000a500130010403040201310107010b00051c013f013f1918010c03012c0504ad020b000004bf02010202031800070101067e0117091d03050407010708011c0504bb02050201130009680111072502011d0301140504b9020c020103010205010204050101070e0407040201010201020401010204030201010504080b05260504b3020700000406070101010125080201018d300301af0605010402140000000c0805020203040101025f00080101012f010a15040101050301010131200f00090d0104b902010400130101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block34 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 1039 0x4eb020b0f0302060101040b000503e2015401050302012206020701180504e90203000004e31500050601d70201030005069d0101010005078f010101000507c6010101001807dd010e1106080138220305180c0b01010e0f000707b60104e9024b020606000502dd010306370101010908030b0101140504e50201016619011e3a190f1508040c0504df021107110f59050101051605202b34300005029c01d9020602040202010101060b0e60124e09081011140005038601d702010504000501010706860101430f05020501203130180701011c0504d1020406011d5c04340807201f331f07040123000704e601120103140e01512d323009080a060e0504c1020e0103011700060596010604cb013a01000701ca01090702000501bb010501b9012401000503cf010504f301110c1503000604e9011302040305140504b9020205010203010202204c080f0808010807790701140504b3020c240005049b01030102000511010302011a0b05000503b7010601cb01010501011101070701260504ad0207110101215e01120e01620e050403011e000503b601a30219000004e102040203204e0407060150301107070101100504df020f04020501020202020201011110020a060702020321160504d9020f03010202033e000603fb010703f7011716040404030301211c0504d70206020407110804035c03124728120708100504d1220005080121420c0208040201010a060f3130031e140504cb14000602dd011a06520a0401110f2024180d080f011410000501ac010602dd0103110a560d0121710e0101120504bb0208040414080403510c03110f400619010819120504b902050304690e010a020301801b0203010e0504b30203013d0005029b0104020202082606000601fc010a0809010201031a0504ad0215000004d5025a13000502b1011a05010a1202010105040810120504d1020804020206071549387010010c0504cb022b02022a080428000701f101060404030005018f010301041804000502a1011e02510807661f120603010c0504bb020922470b0807051b303010080301041f000601a101030604010105000601be01050184010f11080402010502080005320110080301050102240504b3020d000004cf020f03020102040401011426040c08070522000501b501cb022d06020500057d010203201104040202020900057f0103010200051401021e0504c102080201030a00063b0103010101161404040404010b0005470109080c041e0504bb0206020401010202010316020e080d2201100504b90209000004c9021201020501020406080a030c150432000614011f03160504c1021601050101010201011000051a011c13020805010103020408101a0504000004c7021f0101010101300b020101040204080c0301120504c102032c00190101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block35 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block34 (.nil))
      15 93 0x4eb020b02040806050201012f016728011601d80115003d530104eb020b0103010402020202023101810e01972a280702120504e90203000004e32100050601d70100050601d10100050601c90201000004c7020109001b0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block36 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1719 0x5870200052001ed0202060219130b018e0225019b030918080401101500052a01e50100050601d90201000004d302060209010208060203111e011204071700050af8013001160502000004cd0236691d040601018430370203010c0504cb02031d00050d96010101001a0db301058502060201050208000505f901310702000508af01021e0114050583021b0204020202080811151200050acb010a0701070914050581020d0204030201126c01226010050301040301120504f70211030324000601bc01062103080802021f0800080b9f01eb0207010705000758012145011305017908110c0301160504e9100006028901101001510827203e0209080808120504e502020e08040201012013021c000602f701050b03020205000502ec011a0504df021503040101010b000603c7010803fd010f19040201050600051e01031110220504d90208000a04ad0104021403000c04b0010103040211030204060101240c000503b3010804eb011e02430f0807120b0162110f01160504d10208041400060398010701f3011f01011001070402010a0701020204070111000506820115040203750301010501202049080f01100504c1021902120e601d02013e270c0a010123000506c001bb0206020203010700061401234815031108273e23140504b90d00050191011505e2013504040201110407000508850101260504b3020408020208180261205f1c0212000506cc01ad0214050202040202040105120f110b02011904010216000508a201a3021908040405010105240808020202011d010114000501a1019d0225000005042b0186080201783a090302022f0e000000060304030202011f00050795010701d601bb030201b30c251c1406071c0c000a079401eb020903000a04ca01205e0101204008160211080701180504e9020e0a0d101b02010108080e040c0504e5023301010406210a07080302010109070107060102140504df02033d000672010204620402120f6009080e0101140504d9021808040201111009080202031e000505ea010105010b0a02041808000502d90102020301020206000907830168090805013a060120110f411c0504d10204020105020117000506c1011c02050303010307000701a6010904b70103020301030102022a0504cb02060201020112000613010102040b0206020408000601db010505c60107150a02220504c1020602042402440e04040619070130271c06081b000502a701020202040403250e0606010808080801100504b9021a060149080806012030121e120901010202120504b302062d00077b01110e014908080103030719402009081010000502bd010c040201020206000801e301210203020406020408000601d5010311020201030701240504a3021b0e0007029401e5020403020203186811050a303020010e0504df02110307040203161b200b04010c0504d90208270005110105010203000644011907040201030102040101020404030907010404060101260504d702040e060f5b0201184c1e20010c0504d10217012f000501c7010504a8010306070104030103020101100504020f00053401200504cb020e021b03512c3f241d040a0504c1020d0c04020202210d0804050101180601010126000501f0010b0100050601076b01090d011b120206010106000754011009030302280504b90221080423031902010115040101020301100504b3022104042200062c010514070d040404040101011b020202180504ad021515000702e901d9022701040206000501ba01070d011d02010104000a3d01180401020101240504d70210135009041447280906020c03010e0504d1020301020308090f5306071f3141070702100504cb021007010237000601cd01111804040404030101011108040103011a0504c1022c0201031e0504020105080501110c020102120504bb02610c0311571107050c100a0504b90202063d00056f01120f510805015f2013090007019701b3020f00000f0202010106020201010301010104020101010a26280401270606011c0000002b02020829000501da010302022f2006040302021a0b02050202011a12000901d30104d1020f060204040201030f0a040d0701040202011500054d01cb0205010204050101230e0b01010108090b1200064a01160504c1020101011a04034316040101213827011108040301140504bb021506020202010102021a03090408040202050122140504b9020900000107008104cb02020143000a3801041c015008040101010120601c0102021c0504c1020201120802630101070a0e3139130401100504000004c90214062f0009010101231202020202021904030101180504c1020313001b0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block37 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block36 (.nil))
      16 207 0x90182017908080601101808230204020201010111040408080816170013018e010206020408300807018920673408121b08101200070191011d0804080e3d0d0804040103032010011011002501910105870200053001ed0203010203060103010202010102010101010118290205050404030103020101190810222500052801e50100050601d90201000004d302040a0204060301022c047d0f0501317038100801140502000004cd0201072801900b0301210501b209020d010e0504cb0203000004cb020140001d0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block38 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 2742 0x59d02010000059b0800050601ff0100050601f70100052701eb021a0507010607000501d0010a4306020404200807030101160504e90203000004e31600050601dd0100050601d90201030005158c010101002215c201059b021c075906010f020e471a021d01010e05059502274717641e0f0d0508050593020508020202140c020170700f11010e05058d35000503890111080601710e01303011080b00050ae101140505870208040101011f02420e060204020101193730090f01081b000504dd01050cd70142041901021e4c30030101100505810f000622011f01510f110c0340120e031b010d000502d201f70202020303020208000913cc01010110050305000507a20111050200060ab30103220504eb02470408000602aa01071d011f011702020202180603011a0504e90f000506b0010902b101390739030301342e3e1908180504e50205011e0201490817000508b7010716431e0b080b050800050ac4010149080f1907510607060c09070d000604b5010d02020304000602e20115080409080f111008000511e8010e0702000801c7016b0b0a11670809080f09000604af0112080c1b050103080609000703b501080302010205000710e201060100080194017702040201020f080621401c03020e00050acc01030802020406120f0816011103050603100504bb020a080602021a00050bd901110c01011a050102120504b90204020402020404030f0d04421b02210181101f000507fb0106030102031d03510c030511030740201f0101140504ad020202021b000504ed01050fa701520c1408471d1c07000509b901a3022403000607010b0a86010504d70119070c0904020203110e022205049d02050712000503ad01205c0202592711100110052e0000059910000649010301000506db010509a501130b01011805000502d40111101c0505950205080402031e02600917302d03160303040112050593021a530d0402143d210f1010010c05058d022f000906d301040403021e0b06080501110a02020e000502e2010587024b0206020408000507ab0109070104090101170402030116050583020812000505e501144f17061e033c22021d030112050581020c021300080ed601040a180105040602020204100810180504f702010f02080750010e01120e40220f0f220006039b0115020e043e0402010101080801080e000607f301140504e9020214600c020d540537050a0504e502064a082c01323008050c04040c0504df02204c010708040201112f420f0f010e0504d9021101040407220807050323050c45000503b1010501011b05090804040a020408020501050201141400050cb301010202000901c8010807800139040322170197290601011e0c000508cf010401000605ae011907590504000507d80143350c140400050da0010802020407200a0f030405040803070204120504bb020808030101010a10050a0b0204050122100504b92a000a3c01010306131f08030201010504080d010f000508a501b30209020400050889010106012009080301040202030908040408180504ad0247020119000902a601010d0414040806000802d00120011c0504a3020305010a000602d9010a08d201200113020205000705920113020203000506b001012805049d022d000004fd02190403590401021108076f01010803010301120504f702150203230e0a02030e02082e00086001eb0216010400050886010f1d080a020814050109000505b401e9021503000508950105121501070b0101011d040b0006059d010602d201090a04110404040404090005380109080f0118050005079a011702250a0b04030201190301010301100504d90203020101036e040a1e334804010422000508f20108010303000605d9010d4d04020e01110f3f241e140504d1020e0404040402012017020a020407010403010602140504cb020c022b000906e2010501120f0c0508070a0608010501021a0504c1020b030501020103020120560406010b140138390d0129000707bc010101000a05b90119084d1101594801140504b90248040201020301011500070e0111090605040805010209000504e7010d08040504000607ed01b3020204380e150c1b020240364b110b0401100504ad16000602ac0103010203000502b40107010750080103020112080720401904041e0504a3021f000004f5020105012157680b070f1804050c0504eb021402015904150e3e0a1028010c0504e9020602400005028401630d7e121130010e0504e5021b0d000501b8010c1e080b02010102070807040401140504df020a0515000504f8010120510b0201011d0231300613040e00066601d9022b010101010c1505040502010404040204060810140504d7020d020202130d03510f1d4c17190205012b000502bf01050a080300056801200d0103000502fb0101040d090705000606960106020403000501a30149080804021e02015907180302020101180504c10204031f4a04040906622a100301010e0504bb021408020102030201023100061d01200905032701050102180504b902240f000502f301020100060396010a05a4010d01000603d1010701cf010d08040300060294012e0504b30211010a020c1c040804040403150404010201120504ad021b1d000705b001e902071d02015904031d02012039100806080101120504e50214021b000f01f601090c030102050007048a01010301200504df022609080201010203050b1011060402030819120504d902270402050124000502a2011f04030e0404040308110404160504d70202050101010404031f441d1c0430440d100504d1020804071d020151020d1d0221440505030e02120504cb023d0007039b010e014d0408062001382809080b0401160504c1021315000601a201020203082508040101020201090807040311000501b201bb02030303020422480e5f3010020e010e0504b902060217000902c90168020808040101120f3e1a2801180504b30215000004e10209021a00057d0104010103000902c901210f0503000720011207070101220504df0204041e01044716662d1114000601de01010301020105000524010503c00102021a060701030102040101020401031c08220504d7021805190006018201230e010403010302010e080b000601a301011a0504d10218020609000701a901020e02000501aa0109070200065c0110080401010102200504cb021a01010105010204030201240204080404031e000501810105040601011c0504c102050102020206013f0129080e251c202029080b010202160504bb0209030302030103010101120c0350010704020101117f0503010304011c0504b90211000004db02020602040186070a500c350a0504d9020202020201061c7d4329080b03020e0504d702050271000901f30108040201010d030104030a000701c6011504030300050d01240504d1020304020109000801c801126b04114d3a04010301160504cb0e00063b012601490c020204020110103030041d140504c1020f150005210107230204080a0202011401080101010116050c00000107008104d9021c00052a0106011e1007040401010e0c0701120504d7020117016c020f0f7c04010a0504d1020a0103010205010204020101021a07110903080407010e02180504cb021e0502431c215b0a0c0807010c0504c10209000004d3020601010259000518011e024519010101100d023d4104160504d10204130007010101112806010d0305030102010104160504cb02051400230101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block39 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block38 (.nil))
      20 162 0x1b018c010f060204030504030103010101013007120804042f04020101011a1b0016018501071a030103010501015504072306030103011213002d7f01059d02010000059b0800050601ff0100050601f70100052401eb02100b01010101210801900501011b0a6a312d04120504e91900052301e30100050601dd0201000004db0204210f6e29244d48280404010c0504d90203000004d302012000250101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block40 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨503,1,true⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 3776 0x107008105bb0207000512aa011d550b010211052a40110107050d000506b901b301000a14c301270b020005078001040709060202080203011a0505ab0211080402031a06030e18000607f60114020403000506ce01a50203030007028d016204130402011d6102110c04140505a10208120006028f01190601510801050a1006314903010416050595020a0504020302011b000768012011050304000609a3011002030301081e07000505aa01190251010e12462503160604010e05058d020602040403110805025108040311012e3a0e1801140505872a000706bc010711c7011e150204180402020800050783011a0505830206020308000606fa010d53020f0d01011d5310110f01160505810212000516d6011205010811020204020900050c9b010408101604000511c4010e031f014a0f071f390d3305040d000513ec01080402000501b50106170f04010708030201110b00050cd901e9020c0201030107000608ab010604f901180402000504a70104030103000501dc0106040701060406000601fe012c0504e5040005028a01176a060d133f21160a010e0b000517c3010304061f730f3f1710030807090d000511ae01010106010302011b065804020101124e09071021140504d7180005019601120c0340120b01010109175a061906021411000505bc01061092011203421b031f7d070005119901cb0202000705d0011b0503400a070c010101110f4f22101610000513d601060402020111600a02235a06110806011000050abc010616d801020311080403510c0201051404037c04011100050ecb010107030300050994010e0e015107010302016e2b070c00070aba010b01000504ab010349080e01051803202a320301010e00050aba014401000807010d04f60118040b03000604e0010516ca010104031104000507e101012e0504a3020b0107040a000508e1010d0101510805000502a5014040110c041805049d02030204080f1f01070a02020404030e030901021d000609b6018b0206020205000b059301661004050101197f0405180504890239000005a714000505dd0135060518040202010c0505a5021109011a161807080b050a0505a11b000512d30101170905015906130a043e330f0112050595021f0803010202120109160a020220000507c90102010006058b010b0402060205000601b801082108040404020a08080501021805058d020813000539011d4c1402150537301801070b000605830128040101012604080b020101050407010711000507db01058302020105000511b0010814ac0102100c020504040408000609810102011e020122050581020303110f510820690a050c040c0504f70204011d00050c980101190502450c08030201613908140504eb024b02040216000509f001300204080201100f02090005099f010a0103010205000605bb010611dc010709110a02030600060eff01081e0504e502040700070ac5011e030b0107080207000610d3011001000513c901090202000703da011c075a1f0740022e0d09000704e801040204020205000503c0012105040804000503c70103010006109b01020301060400050ff201d70207080105000503cb011d4e0e03020120720c04120504d102040a04020204241503041f04041c000613b901060104030102010201120e6001110e3941081200060bf801055901200342110d1e02301f320a00050bf90101080202040b1a0b0804040621010e00050bf9010501000507ef010a048401060eeb010f020f07020106000b108f01100503010501022e08000608fd0102020404021208030103510f600b0b2b120504ad02070103060101021c000b03bc013f010109080c02021a0504a302080e000507ee010663080d01011147280908101205049d0209040314000807010903800124020408020203010109000502a60102020301260532000005a3020e0103011000060fa9011607091306072001120505a10204020614471d0101011a661f01010e05059502070122000503d401126b02012159070216050201011405059302330204020203180809080206210102041005058d020728000504a8013210012b060c02326720080112050587021b020d160504080c010101020e07050301011205058302170303022c000508b501200504080e0a080403010a000505a801180100050498010d0201031e15040619010501020e0e000504a801030100050a9101490f08070180020e010704050c000504a70111010304180f1b0201011b03030d000607a0012d0402020401062011040a00060d980101060303000605c701e502080300055f010219054b0808075e0b0b2c010c0005079a01150100050e860119075e01011108451e071604030d00060bdd010e040103000803fc010207080e110901020109000504fc01d702120618030701602030300912050f00060edf010a01000502c6010d0101090bfa0110080402010106000605d701020100050af0010104030103010202360504cb0211060203020103140005028801051b081502011e0101010a0005049301050704020101116805012031150e2504040112130006048f01020301020320421b020120302d1308011000050dad01b90206030102031f4b070a02031d023928020f0606021600050e8501b30209010202030700050be501720b01010161111f0809140504ad020e0405090c03510403010601194522130d0121000504890109040601010c0201110f130618100e05049d022f00000507050105040126019005010414180548680d020214000000040c02040302021b15180909030201131d01124200090dcd010587020d010101040109000840012115040302010a07010701030c00064201058302070202010302020a00080697011f015c0201120e7d0102021a050581020d01010501010117000504b301031e0d04040202020202180b000a06ec01f702080404260608020a01011009030210000507920105059901020405011a0402520c150d0130400c0410000607aa01570202020303011c0509000605dc010f0c0203011406000507b601050402000507910102010006079201040c08040301010601180504df020201020112000708dd01010110110d0e02021904020201180504d902310a021a090d0804050101020e08040202012400050589010601000609c30164010c0a02021e023d241c0104140504d102010206020407101049080f113f3606050804030126000608f1010402020007049101210207080d0101100b020103160504c1022c050b0201061308050408080b1d0e0504bb0224000607a80104032003020408020604030c040b0e00057d01b902030e0b010915052009080f010c0504b30213000704a6010508b201115c0c04031c04483801160504ad020404190b0201431604031d02393801070405120504a30223000004ff0208032e0007038201014b14122f301009080c04140504f7020d1100080992010c110d080405000506a2011b0204160504eb02040210040e5a060f021030153b010e0504e902150410201f000502ed0108020e010601011008000502a0010301000504ba0149090e0102170601205f02120504df020606010104073c270e4f501811081e000502a801020202000805de0106018a010b04111808090810180504d702080402140c50040f11710f03040401041d000502a2014f020603000503d8010a10020510090301010121010c0005068e010801000707840167080d016e131e0101010a000504c20104040402022c0212033d020101a00c1104100504bb021d20793f28050b0102050202220005019d01b9020e0106180502040804040c000502fb011a010203000506c201b3020d012154090311085f0a1e010c0504ad021d000004f1020811040a05340201010a120201020e0504eb0206190221030b0a040101011105040701100504e902021408065e02010c0d3f261b07010e0504e502140a010758000970011e0209080307010101011a07011a0504df022110170908080402070e070101040e0504d9024e010528000503b501280408080402010c1302120b0005029d01021017050408020204070f010804050f00050692010c04140e0151672808110301020d000706920102040200094f013c0101010104020407010601030d000539011e0504c102010402020405220d04040407090701080206170005029b01120d4a080c02120e3d1b0e0c0b030101100504b90202010518000545010502e901080749080804031904740806021a0504b3021900000107008104eb02040501011d02014019060170100b0e040301120504e9020b030102020301023b000603b901231902020804040404020a000503c2010502fa0104e502020602040301061d55040403207d0202100504df0208031a0005750111020b025706031147280917010d00050384011808075d01011e232216081902060e0f000501c70101011109074514010353141c210d0005038a0103020102020106000602a401720208020102110f3c242001180504cb020402020101126008020201010110010807018124000501cc010702060101010600064801640e0e1d040181120504bb020a010e00050290010403020101110f06140102021c02020101180504b90215000004e302040201030121000509010402072504000553010601a9010a07010f011e0504df020111241c01df12090201050a0504d9022d0b0f360701010178081e2326000502ae010205010301010101120f4e0a040201120e412908070107011819000501b9010501020405010d050e0a08040c0005018201140e140504cb0213030102020120510a0202011f2129171f02120504c10208010101030102050102280005580103200d080401010203100702030201010120050e000004e102070102011d00050194012d12310803010201018110131a04160504df021d0206160007019c0122020c0b020218040305140504d902150204010102020101021321040406010c110301140504d7020407110c530d0311020a037d3400051301d10202020201150b43110c60182503011000056d01030102234b060f10013f1e1b08100e0504c1020d000004db02090303020301030201211b0101010101150801010101160504d902240903041c190c0c060108010c0504d7020b0b4700050301020101210907042c01100504d102160102140b010360091403443b020e0504cb02092200250101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block41 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block40 (.nil))
      21 86 0x5bd0200050601a90100050601a5020100000589020a0a0208080102300188050301a2360c0805100502000005812100050601f30100050601eb0100050601e50100050601e30201000004db02010900270101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block42 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,false⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block41 (.nil))
      21 108 0x5bd0200050601a90100050601a50201000005890204050502020208042001940f30484424090701120502000005812200050601f30100052101ed020304020a0402040401b7080301ef31020e0504eb0203000004e51c00050601e30201000004db02010900270101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block43 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block42 (.nil))
      21 121 0x5bd0200050601a90100050601a502010000058902040804020101030f000d01010130280202010101010226010701220502000005811500050601f30100052701ed0218040204010102042729080305050101190206080701160504eb0203000004e52200050601e30201000004dd02010900270101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block44 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨499,1,true⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 4998 0x407090101b7040601b50b240e2405060e0000002e050117000520ea010609b701250601032b030101250309011a0d000a17a201cf0202030006129201096522380a1e021e01100505c502140203010213000504cd011804040c040701010b0101020c000506df014701000502c4010523f80102200908040404020a0808030101031a0505b302220303250403050d0104150420000625c30105ab0203205120010e20400e030b0102021100050bfb012209020005158b01071fd2011a03010204000518f8010104031a0400060bf30107029c01120701045408061e453b040b000506cb01031012430f270533300911070c0505930211000603df011e0410131405020108000506d10101011e4903080d0101110f5811180e050587020e14000510f8010d6d040103018e08040104100c000511880109020406010180110e01301e120d0c05021100061187010d08040203110f5a030101010f412905130b04011415000515cb010204041b01075a030101031001880601101100061bd8010509cf011d024b0f04031109053130110b0302160504e9020815000812b3010b09c50121060200080fd9010512ff010602b901050c8c012e0504e502060206080006038601101213030005029f0111080200050af2011801000515ae0106078601060bf2010317071104000602d501110d0102011c06000515a201070db8010202250f01050202020b15020c000516e001d7020803000606cb01031512010705000601f9010501e10102180504d102440208000a0e011f080503000601e0010702b201090602080701220700051186010e013107083502020403312f203504070111000506a3010601000511b3010201000704f401070ac4011902030300071cb701020102000606c3010304012a0504bb020601060202020369080c03110c03700903010301141d000618aa0101050101020106000618f40114024a030005188801052190013c3d060101200600060bbe010606b4010719e9011e0b01070400050bd101050408101c0504ad0203020b000502d001070af40107015d140f3030110c040a00060bb601020202000a22010f03080403590402012071070103051c05049d0207020417000515f3010705830111070110080202010109000501d2012101000605f701040202000516c901110807510c53250803110f0114050489100005099d010501d7010201000512b4010601110d0161150408180503fd023f0f00070ae701c30213020605000607ee0119070f0a050704080205060201160505bd0204030301115b0607075828120e010e0505b3020204010566197f033206020731000505ac010c02010101021e09080e0a0f01030104100505a514000716e701194f01100620013f211008010c0005018801a10100050b8c01071d02520f194510030f100801030e000705a8010f01000703bf010917510c2002013e41020a000505a80101120c02450d0807110905720e020e05058d022b14000607c1010317091d0206040808000611db01031605058702192d0410070202030909020d0c05058316000505c3010514ab011d13020404060115040701140c00050efc01071e024f11110f3f33040303050d00050efc01060785010140230309010c0700053801804001140504eb02180900050cd601060f8701140f050406020603010202100109050f00060bfb01e902020c04000501dd0103010007189a0118050201020f040402020a000617bc010d02040300085c012f0c0403000612d8010514a601050acf010201110c600102203c24110d01010e00060ee70105040406016908040405344e3c02020f00060ee7012c02014002170402011f015525050e000513ca01d10227020202040700077c011f0209080503040309080808180504cb02010413000507b70140060b0300050be10156290203000505af01050cd9010a070f51040103090f0e3947020d000505af010b0e01020f0e014c050e512f01190701100504b90215040302011a00051ad8010502fc010336041309030101080006198f01b30201030202020208000550010615c3010f05040807030207000519ee01ad020e020204061307030459242340210e0504a30215010102011a000813f00102010809021204080404040b0005198401031e05049d0205070005139b01040102000901b001110f110c02010e020b020102011e05048b11000501ea01090dc6011c06520f1108066119030518050489023b000005ad02031a04750b631107040103010c0505ab26000507b3011f017907421b031e02010e0b00070580012052080302010c0d073e130b042001120505a113000615800102010201631a020101120e304c040e0006058001060402011e451c021d0241220b040b010301120505930217180007138d01020102000602ed010c1904080105000507fa011a05058d02091907510f114f2509040c030c12000505840102011907510805011a2729051101211005058302020515020101023b02010a0d0402020210050581020402042c0006019501020201012612040201120703020d000510b701f7020304020202011f4a080e120c412211070813000609c8010d0101112004040501050c0504020101011100060b9101e90247040204020208000506c3012004050808010401120e020b00050cf601190604022302020508070701021f0e0504df020901020117000904b001070ada010202140a05030107000606cb010711a0011308060101012e07000511ff0110020120471901100f3f251d010e0e000505a40104050279070d040e39380d0b0007149d0104020200050b8d01320b280d0801030201406908100d00050fd70104010704010101214217071f017801030104120504c102111800060bc6011e0b02060c0206040503100b0005128f01020502000605bf01170206015108040311080738410d00060fe301050df7010201000606b40104020106040403010704020b00060884010b01010201220504b30205020c00050f8e01140c0203000601f8010e6a0810140504ad0209000705c20104041c400908040700050d9a010f601f0300050bf201a30202000605a501180d0101490808042043062614010e000505a601120304080e012d08030106011a01020410053400000107008105ab1b00050a96012115040103020307080701010601120505a502080407190402015d03190245021e10082300057b01a1021d040202140f0b06040b000603f80111010e010114050595023902020101012009080103020204051f1005059302062000050fbe011a08422f0c0330301a071005058d020e10000505d8010603fc012604080804010b080402010b000503a4011c050587040005058b0126520c02010e03470f2901070405120505830208021500060ed601522f301217010b170409000604ca010901aa010510b7015001000809ef010c02312907110e0101200504f70207061000050d8c01080101060baa011101000709d1010107030204220504eb020101060d00065f010609bb010111010104000610f701030607010d0102200504e9020c02010310000e018601020f0401031c0301060900060496010b0c04031d01025d010112094422110810000507d901df020c010400050aa101050d92015a02010300050aa60171010b0103011a0504d90211050801030e050b05040808050101211b0006048e01050ca101020100050ade0103200a161001050b080005048e0114020103000705010810a701211901050e0806000504b201011e0504cb020807110f5504070f0a47021c02211400050480010d090202012149160110104040010e0504bb022c035108060120302b01080d0f010e0504b902040201022a00050501010102000704970110100502020500062c010706b901070a0f01280504b3020806010e030f400b060a0203110e017f1900050cfb01ad0202000503da0104040e15490808020203203018290b0410000503fe010609900103020107190149080f70010f1b02041405049d023100002d0202020343140404080b060c050202020212000000030903060532000604c40118016807212f0101b4060601160d00090bf301058d020b011e02015d146f1001010f0c050587020f0816000608cc012a100401020d080202090005098501160505830400055b0106010317461c041907600a150101120505810217022003421a01200338360b07010e0504f725000506a3017808071108050238280d020e0301120f000508d50105021a020451204b2d080206080e0504e90212021400090be101041e0c06060204030101010a0807040f000506fb01e5020701030500060aff010c4e060b154b24110c0301140504df0208071e0c0b0202050101030204080f0110210005069901041e08440e0e01100f016011020d0e000608cf01040202021a040349080818080463110803031200055201d1021f020604022c0808060306090403010812000508d5010d07071f015f010e12203f0c15010e000503b4010a05010a01010121230d08090c0504bb02050e0404030201012e0e0201070a010805010101140504b90249022c000501cd010606d8011e0421050405000706a001b3020301020203070006038a01080460010101110803010320490804040411000508b101ad021908060301020c1007090c000709d9011705030101160504a30225000005850f000506c40120451c10502603180c05058302060e00054a016d1102031e01810c0505810202020402040412000508ce0144150501011e0230490404160504f7020411040709071009080a0202010b010d0701120504eb02172800051d0106059f010a05cb0124060401040005049b010805b70118010304012c0504e902350403031011050412000508b301030504040301080701160a000507bb010201011b560206071e02203119160e000607bb010a06020204000502de010c2d0403100801060800060aa10109070803010500050898011b05010a0e04020408000507bd0103010403000509f201041902000501b8010301000602b30115020402010306000502e901080470080804140c0359170404090e0005098a01130404031e024d100350182108100e0504c10201070205011800050991011f014c14110f4020040d0b030c000501b201bb0203010705000507d701110a0403000605ae010402010110080402031a0504b90205010301021c06015f010910073f110d03190701140504b3020d0c03051b5e0101130c01601d040e0504ad0221000004f90201080402010120014b1420413d024e000503d701f7022f0804000502d201110402000702f3010908030401030401180504eb0c000601a40115018c7003010c0408000502c801040206020400050196010c035d0311030b3f221107010601011810000502ca010201050204000505d801051b090806040101030f0a040301180504df0205020116000704d901130805500107060006019d011f01303009080b051e0504d902021a04540803010212085b0f19051b000507b4010504030102050005069f010202030e12190207000605d10108010303021c06000506a10102060204030e161504020203110604020111000707a4010504cf0104010103000602980113010c1104040202021207090c000504cc014d04040406011e02090804020c000505c1010515020204160504bb020105020d000637011c0d0807010302010a08040408160504b9020a0804070f0a065a0d0b4f3e1e000505b301b3021b000004f10244030a000502fb010601fd0102010102231c010804080906011a0504eb02075b0508094f180c050808080c0504e902090425000503ba01010100095b01310701040101120c041a0504e5020804020105020115000501fc010c14030d010806011908160504df02072403431c01100f400d1f160c0504d9020301021e48100a031f6409050d2d000604d201d702010304010600087101204e030b010212083730180701011a0f0005059a010a0602040401010107490c010101021010000503e9010301000703ea01040e0a0104440d0704020121404001180504c1020e02020308184009080c02017f0109080f01120504bb020d04042e000503840103131e0404000602b50105038201070107030203011e0504b902170000010b06060301012a01840f0201018f062b2b050112000000120b2801910760631e070701010c35000904860104e90202080301020201166702041c013841061300054501e502040719075902050d1340111710040411000602e601550301020105000502b3010f0b060c04000502e30102140504d902160101110e015f1208060140220e010e0101120504d70206020420020543366502110c03010e0504d10206020103010205010204210209040404040402020304010408101a0504cb02070b010701030102031d160204020201010402040807066600064c01c10214040907040101013907010306080808100510000004e702080401010101146104050340421b0301100504e50210020632000501b8011c010101030e08030800052501100e0101011a0504df02110406120b045d02075a0c250e020e0504d9021f06022000070101010a17110202040601100704010102021a0504d7024d0501020202010102021d04090803070201270005019a010807011a0504d102020101011b560e015839080501020e0504cb020302010203010301010101115a0402080187180801140504c1020f000004e102040501010e070b190402110c02010101100504df02030203010302010109141f0101011d020102120504d902011f014b0e0125013015370301010e0504d7020711551703031d4e2e0301010c0504d102160702022a040404040501010504080404050201140504cb020b000004d50204550a0a55112d05080504d1020301b8002d0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block45 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block44 (.nil))
      25 183 0x5d102230606020102030232120d00050185010102220508140600054c01c50100050601af0201000005ad0206070802020802010104010101010202270a21080101020101012d041c0505ab02030000058f020404010161550104050102890c07010202100502000005874700050601f90100050601f30100052a01eb021e01020501020702010202030201040302010130110c0807020130021c0502000004e92500050601e10201000004d7020109002f0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block46 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,false⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block45 (.nil))
      25 181 0x5d1021d02020201010204020203220c011e0405080101021f0d03181c00055401c50100050601af0201000005ad02040202070c000a0301020101232b04080101020219050407020601200505ab02030000058f02020a1f000501010203290701810e0127691a141b18140502000005871500050601f90100050601f30100052201eb020204060401010408060130018f01c11810040401120502000004e91d00050601e10201000004d7020109002f0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block47 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block46 (.nil))
      25 174 0x5d1022a030401062808171811011a02040e1200054d01c50100050601af0201000005ad020b0e0402020d0006550102035c0201011f01010404030101031a0505ab02030000058f021d02061d00050101040102120645140f0c030101140502000005871300050601f90100050601f30100052801eb02070103010205010202020201010101311d010e03010316080f011a0502000004e92300050601e10201000004d7020109002f0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block48 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨491,1,true⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 6811 0x5e9020b027b031c040263100a0d000510d901e702080300052d9f015d0814372a1f06020e0505e3021c0c010311000521cb0114020418010c010700057501dd020803000731ce010201000506bd01110a02030006128001010e011a0505d7022f0303040402011f0109080814000510a6010104030300050ea701031d0241030f0b2002610f030e010e0505c50202040104012151011f0965110f20000607d101010204040400051498010f120e203f011f070005078201b3020f040204060005248e010101000510fa01041502000505db01130602071a0505ab02200101060d000611b20117071d0516040203080005159c0105010601010500061bb701090e0402130b010108000516d30105a1020a0305000511fb01060de50107590564360106000512fc010595022704000601df01052ad4012009060204000627a60109080f011a05059302170a00051395010f40120e19075a0501110a03020d00061ae501100100054e010525be0159061a04621a0600080eb7010a0c01020302060006340130070603020f0808140505830c00050a8301052eec010a06015d022130400c02030b00050eb701490100065d010805cb01140302020202060007058e0101031e0504f702010709000727d801421304051b0760110805030b0006279a010608c9010507de0103250f0404070600050ff1010401000517b401060ea1010826ff014a07030504010121601806030c000507c2010f1d0201510c050f0f48030510210e0504df02290802020407110f050301080d010112010203010528000611a001d90202000510d201080601510807027c020d03100c000723ec010602e9012201420f0107131143390a0005308c0107028201060ead014908080202030a462a051210180504cb020e01010115000701e5011f015a04010e13302f1e04160c0005278e0104040601205504184d060b1a080b0301011100050ed0010f080302011f5704046c04130c0005148f01b902010101020407000703d40121710e013c241908140504b302080e000606a30111010e550406011f3922061e030d000507e7010701000605e9011a07420d0108060005670160121e0107050006198301a30206020505000510890120510a02010110020c42210907111605049d1200050601072a9a010a039401170301020b04060005038a010601d5010501c0010404082e05048b0208000c04e2011d0101014905000529c301070997013939102005048902010204030c000602eb010626f10109080203000503b101060fd60107010603000505ce01260503fd0204080508000672016002020c080f302f190504140503f7024b000005e1020f040206021b000606bc01130806190402120108040a00050de50105dd020703020120530d0120380a18060a06080103150005019401d7010005288e010613cb011808010a0400052bdf010505cf020a040107000701aa010525da01040201090806040202010f0207060e000613e501c502060104000501b501130d433c611f020e0505bd0203060402010512000815ef011e1502040103020a0810180505b3020c0211600c0d144e161f0a0505ab0208010602040402120f510f110f700107022f00062e01a502110204000667013f02010a080708011009000513a601030302000604aa01235207200403700a02040114050595020e050101041500060101060f010801000524e60101070200061ed7010e0b02000724e70105930200050df50102030200071b9b01200b02000702a001050f0a020205000606e201190a02031208060207080804060d0a02020312130008138a010725040806040203090803040c000501fa01061fc901010b01030205000a01f00170080203000601e301a1180200061fbe01040100061499011f0360114f201d0202120504f70229080c15040f101500057e01050cbf010512ff01020202040501211108030201120d0005078c010401000517d101080100096701092f0c0102040b060406010b00061fdc010706c5010503c4010c530905514f01070005228701050ed4010523dd014a070b020101203f031c1e04010d00061fd4010402051e4e030407000504e5011f413906020500051ca6010e01000808b401052594010a100902040806000617b001130c030204000517c301070502000605010301000603cd010618f5010f0100060c9901170202020301220504cb0a000504b8012149080c02011d034233040301040e0005228101090100051f010506bc011d035f1a040360180301010b000717bd01250100050301061ae5011b0509010702020403041110180504b9020c02061400050498011a640101018a0708050900060db8010519b50105013e38030106360b401019080a020410000517b8014301000553010812a1011608022504080808080006078d010805011011491501011f0130141c211005049d022315000511e7010603fd010b120403000512ac01180a02041805048b020900050ad60101010203000611a10103030204080a02080301080b02031c050489020804040317000526ab01034409080c0500052294016311080701180503fd0245000005d5020b11000a07b501053c0907010a0207000502bc01cf02140704000514e5010311070302010112080701120505c5024c02010514000801010521e00102011102020406000503be011e011e0505bd020b02030f53170403110837320f070801100505b31b000503bd01061ee2010601510c03091423401904010201180505ab020e0904010101021819020404180401072300050cb601010502000621010814bf0151010b200279040103011a0505a10e00060fde01060baa01120702020101060407010a020201011a05059502210f02021c190117070402030c050593020402010329000703ee011611110204000507a601010b05010b0201021c05058d02170302100005128a01590401041b4132050406010b000606d90111020b0300061eeb01020602000822c7010201000510e6010d08030102031d02015306061e41041e110c02021415000515a3010605ac010501af015501090320710b05140504f70202060310000514b301550404120a37121e100c0401140d000510ee010206040203021b0260156a0219070e000815b301053e0105019e01630f040401840219190804010c00061dea01e5024908020206000609b601130d1103000506f7010518810102020200071dcb010301000820a6011d02010a0701040308000657010b0a0301030306000815b2010501010104000a01b5011f0100060ec9010720dd010d0110200504d70700080ddd01205104040205110f40041a0b080f011610000506d101010302000d0b9501140f02000509a601060fe4010e02030300050c8301030100051b83010d04060208470c050b0301010c0504c102020613000501d10108164b082008073c3507090b000506c90106040603000a09ec01210c05080305000511a601070be0011e0504b90215040602030a000907e1011e010209080802020214020407011c0f000510b701010100090fe9010601110f0400050dc901020301010b05050301050201200504ad02051200051e8401040228020408040410080202040502011611000506b10102020406120e015d02120c033818021f0c0312000606b1010802080203110c03510c031d43200908080105021405048b0205060101051e000609920111600c03110f710a0201010b00051ed20189023f000003010501040502010405010104010301012f011f06051b00051ace011202050501080201012400000019090303010203081b11260602020126040105011422000a0fec01bd0100091aa901071092010e01000514cc0108090e02011a0505b30214110402020102021e1106040203100902041c00050bb801ab025d032009080802090006079b010505a001120505a50202030308000905e9010a100f080403010308000701e3010b02031e0505a10204012001460b0e120e5e03030d110e0505951a00071d9c012151070104021e2322130b210c000509fb01030402040e040e520e011a661c030e00050ee7018d020603000504d60150040d02110c333f010101060801140505870208040216000d0c8e01211d030907010607000706c8011e05058304000519c001630f0803000606e5011701362c041908140800050a8b010601da01051e1103000503eb01050bdc010507c301f701000506cd01240601070804011a05040e0b000516fb010101020007038e010609ec01050ded0105040701010306000617fb01010702000509bb01280504e904000510bd0102026c1202020101802e1001020d000509fa011204010304000505e2010717c8011902020204000519ba010101010a020604040303020b00050ebb010d01011903045d021a27231d1d040e0f000505a6010701000502b401136b206319030207000509ee010401010604020101110e5f01120e3928020e0c1300071bf101020202000510b50110040f0d0301040404030c0f0204160f00050ed10107100904035106000508dc010f0f301b090c200108000505b601010107040201120807510e01047804090810121300050edd010505b90107060b0f510804020f030f601008040510000505ba010f1f01420f08020401203c22020202190301121300050edd0104080403000701dc01051c020b0805000505b701100c02000542010505b6010901000609950105011c04481701011e32302001140504a302080714000613da01190355040403203846010a000705b8011302040807020600083a010804020a0400050c8c01070292011e0536000005b9021a0202050911011c1b0d0a0505b3020603040202041d000501ea01070f01110d011101060202010900070eeb0105ab020407110c035d02120a45041b1910000517930105a5021a060500060287010d1c080e0110010b01010102140505a1020b04020615000508fd01050a88011c050406020404040c080b0202011c0505950213012140110705020111010b03601d0410050593021329000601bb01215001090302015f120f0a00050fac01058d0203080e04031c1e01020311100c0505870215040404030301201b02030b12040e05058302046909062b000512de01110a46400400060cc7016c08040407035920101103010c0504f7021712000a0ade010611bf01100608090804040402180402041e0e00050cd10113020102190502592050171905020e00060997010d040200050a011111060408040600066b010a080404081806000504ce010901000a05b4010504db011a0204120304072008000611b201230e08050101100b05130204040201021e0112000616c7010505010301000807ee013101000514e90113080402030500060f8001040407112405000604b901050b0a03000504b1011401000604c601050af30105018301131b0404040501060408070401040e0005099b0102020403000503d601205404040f0908073f1d1d08140504c1020a080807200503010808071c000512f9010508930102160504bb0500050301040202030d040c540f206011070301010311000604c80108180e520e1a07301e030e0c15010e0504b302070405010203021a000703c901100d180402050005019001040808081c0504ad020404050c000502920149080805011e3330040508080404160504a3020b020116000602f101041b015f206a08070709000502ba019d02350000059d021901021e02571a08072040110d030e05059502171c00050ef30106120f041104031e0102030112050593020612000559010606c30132020805010106000506e101081805058d0206000502b101056f01060cbd010e015d010101114f1d14080601011e05058702220705010129080a040102071f000508f10106010103000504c1010e01000609a40101010407021e09080202040b000510d40104010201011c050581020d0b000504a001090b1104080c1307000504a00104f702040802060008098a01540d01120c0360100108040b000704c5010503040304000606b001510e203f04221801080005099701e902130804010103102a0a000509c0010804c101061e020149080807021704631008010304011200050eff0106010006300119064a08081b0b31210f1f0b000507a101d9021d010619017d02013e2b070d0e000712c9010d0202000804f80103230608070500050795010d03050300070496011e0100050f8b01040101010400050ee0010805a701031d0504080404040101110d0103200504cb020406040202110f015b022043023f2100050cfe010302010104000604ba011826040201010d040305010403010e000504db0101070403000607860102014d0c0403110c630319040c00060ac3010a08080402130b03020f0c021f010e000502d601b30201060402021a0740110802020311080760190701140504ad0214020102010121000806b50107048501150f02000502d5010401000502a701070daa0101080601012e0504a3022b0000070403030301130006029d010101000601b201033f1b01020101181405011e00000024070501051400057c012a0625020826060612090009109e01059302090602020208000502aa0120710f202c141f021205058d020f0803010101022111030104091d01011005058702030302030127000502c201471201056130010b010414050583020f00050c970101116c031147162208040510050581020a0312000508ab0101010200070989010220020708040402020315040303010f000603be010301000704c6011d0201440d0e011f013c152803010301180504eb020709100454080501011906551c080801102600060aba0101120f4f0208060a175923030101100f000608a3010706ab010774012107040101050102040709040301040301030401241500060899010201000501ac010201000506cd01200d04040403020111050a00063d010502f401d9020909040405013204040709070104040502011215000508910105040303000506fe010a5c086d320d04100504d1020b0d000603c701065501070a030d0209040404040720011a0504cb02080402040117000505ed01021d0403020408030104030201120f011a0504c1020b01010619000805a8017d0202000502bf0120490803000502c401bb02040300070a8201010c0d64223119270908120504b90204010304050101110e015f01110f6004170221000703df01b301000801f5011d0343160720381b010c21120504ad022500000585020e010719000806800110100c0607020202041d0116050583020501012059050202196c121b0005078901058102020400093e010503d30113020c0d040202040403090b00065901200504f7021d0c05010a051209080a0f000503ea01010501010105000506fe01060100070397010707d30120030604040406000607fd011504050102200504e9021f0b000703ac012005040404090b04070107040401160f000508e7010121440d0b0372280301040c0504df02050312000808d401270d0804020307040305020e160d000506ee010a078e01110c0350010c03110c03710c040d000504dd011e450e0c026b160318060a0504d10208040302011e0349080d0111010e01402b122100053f01cb02150404000606a80106190d0401032f01100504c1020f3f241703032020241c29180c0504bb02081f000505a801011d43190405000501fa01631d020005019401b90213040402040101020a0005068f01130d0d01070202020203110b051a0504b3021f000004fd020c7e01010b060c233010110a05010e0504f70210010f44170203112f51020109040e0504eb023804020101200902060804020103144d000501d1010501f201e90202050302010102661d144c38010601011013000502a801020402040601221d01310206074040241903011414000506c001040472020806012030130d032e0d000508900104010303000504f5010201000504db011c07190202030f01010708011a0504d7100005068e0105068d010f512008073e1a0b1a03010b000507bf011e010101030101070009059d011904020101100807000506fc0102040808020500056501260504cb040005039d0102021c0749080f194a0d100e0b08120504c1025102080203031d0908061d0005150118010301010301160504bb020303010204010101010403010201310f403301018b2100052501b9021900000107008104f502070d00084601031a5f0101012001531d0f0b0005038801eb0202021208075906011359320101010e0504e9020502110c03590412024e250c10010e0504e527000554010101000902e40129080807050407010d0101011a0d00050293010201000602ed01214011020d1f015419140a000505950118080200050d01050c0b0a04070107080005420106040810180504d702020a000a1801070382010e01000552010501000503a701030201030006028a0111080404012c0504d1020a000504c8010101010e040c020150010704010101120c0370080404011c0504cb020a170c49080f1f016003160304010e0504c1020602040501011c034a0808061c0543211508120514000004f30244034b00054701040101230c1210030501030b00053001eb02040908040401011011110c03040c0c110006029201e90204030005029401040b0b1e0c020105040807040302140504e5020402061600060399012a06020d0112070405120504df020405012001430b0b040303011c302031100504d90206240005010102011d03440d08060114482419060101160504d7021b010103020102020101020121000541010804020101030204070102020c00066d011808012604000502ee0106010005018b0101110f510d01511b141210120504cb020c0904041400054401122b01010101100701010201010202180504c10213000004ed0204020404226001130d3f211008040401100504eb02120101060101010137000501b901151c020006610101030e0d0101011c0504e902070103010201011228020202190103030101120504e50201030102270005019d010201320e013907402b15102d020101180504df020815000669011202010b01580401010121421c0221160504d9021400060181017208020201822111020c02100504d70220040201260407010802020101030b080408120504d102040129000553011a0601510b02010111080403690810160504cb0211000004e10207010201010101016d070604020101801108050102140504df024d0501020403010101241105020202011f02120504d9020103050301030201041d5c04204020130608120504d70206010104020201010e040f5c0312036c10080405140504d10209000004db020c211804020104080904010301040e0504d9020504020105700b0401810c080503010e0504d7020501a900350101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block49 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,true⟩,⟨491,1,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block48 (.nil))
      29 146 0x5eb0200050601e30100050601d70100051e01bf022104071404170129050101021d020808101300053801bb01000506019d02010000059502040201020501020403020102040301010102030201052c1d08060202190c030501020101240502000005873300050601ff0100050601f70100050601f50100050601ef0100050601e30201000004dd02010900370101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block50 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨487,1,false⟩,⟨491,1,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block49 (.nil))
      29 130 0x5eb0200050601e30100050601d70100052201bf02060401010101012f01830b240804019502280401121700052401bb01000506019f020100000595022d0404032e0d1e060320020104030401100502000005871f00050601ff0100050601f70100050601f50100050601ef0100050601e30201000004dd02010900370101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block51 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩,⟨491,1,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block50 (.nil))
      29 129 0x5eb0200050601e30100050601d70100051d01bf020e040101012d0201902e7c1a2606020e1200052801bb01000506019f0201000005950264190404040402011d0310290401010325040204140502000005872300050601ff0100050601f70100050601f50100050601ef0100050601e30201000004dd02010900370101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block52 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨487,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block51 (.cons fangEightIntervalAt467component_01Block47 (.cons fangEightIntervalAt467component_01Block43 (.cons fangEightIntervalAt467component_01Block39 (.cons fangEightIntervalAt467component_01Block37 (.cons fangEightIntervalAt467component_01Block35 (.cons fangEightIntervalAt467component_01Block33 (.nil))))))))
      25 182 0x4bb02030108070700053b01a50c2616020101a3150405120c000b1d010a10080202022907010187092108675d041005021400075e01bb021a01040500063d01316b190b2e4b48091b08051405020e00063b0129040304010201010302010301030101101f190c060401190c0a01021c000000111b02022400052201300b1b0802012903020201140c00092a0104b9020c0101010301010101010201010203051719040202030819180504b302032100290101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block53 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,false⟩,⟨541,1,false⟩],543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 565 0x4d90211070103020131661b0806012f0101902108050201140504d702031e00054601080102000505010201020407040101012908061b0a020226050102041c1600054401c701001144010a02a701d70100052801cd02360b070302070107020101480c050111000501d9010f15030207011a050209000502ed010101000503b4010101001203c8010107008104d7020208000502cf0105019b0103201a0102060204070106010503011a0504d10229050132060203020101050c010f0e0504cb020206020404031f0142130a2130200b052001120504c1020d720f1e0220281d0c100a0504bb02020501020404010101105d04080609093f302001140504b90206030d0b40070806040202040c0504b30202140f470a0c031d023d061e100b01010301120504ad020f000003020101070102010102019b0005710102010133170f0404012b0501011c0000001c0903030102030301161b1b040608021912030201011628000901dc0104cb021f0821040d0f090e060201010c0504c102020516000b7501110e015504050101113f301108050101011e0504bb020e070303021b000a4f010921080d0111010b0301011a0504b90208010301010121490905060221580821100504b30209000004c502030503010302010119662041070121080b030101140504c1020645000a010101031a631f39281c010301160504bb020602040501120e5a0f05511e24010e0504b90207000004bf020202010102780405010138030550190808081205023e00150101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block54 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨523,1,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1457 0x4f70200050601ef0100050601e30100050601dd02010300050a8201010100050ae10101000004cd020208020101050102040f000545013301be01921719011405020b001c0bc0010107008104f70207000909dd01040d0e0107070307000506ef010704d201160b1e0504eb020202020203116d1b0730400b011400064701e902170701030102030816040f04041c04081200050388010f040206020402020209210808050e000502d6010403010701180504df0202016809040901015f210513040103190006038601110100096b01165b0d0101021d21401e0102160504d702420e050304020118051c1b000507900105080c0701140504d10206020602041d1a0504040c08040c18000505a5010b02fd011f014908010706512f2101160504c1020611000558010201000803e7010704b2011c040404041305070006280104240504bb0204030366080503260130480107010e0504b9022404041c000815010508ab010301020303050103020102030c000504b30102011f0101260504b3021a0102020e000503010603c4010d05040b0504080c0101221a0504ad02020806130005058d011c051a01021408050102120504a3021d000004ef020220035f011f390f19020e0106050401100504eb0204020303020301030201050c080402010e03053d000607990106040200050495010101220504e90215040422010514040101090508040701100504e5020d060204091e110402020202090a04040102020201310006029f0106120807560801011f4a290601060e000501ac01d90207030201095a1c0120013f21070a07040401120504d7020b03010202031f0008230126040807010302070005039501080304011e0500050299010902ad01053c0115030803000504ce01040101120901020301200504cb024d040211000602f0010119041305040601110f01140c000503ff010301000505010203020008420125100a0118040102021a0504bb02130a024a080c031d333801080c020101100504b90201010203175003050c0319073c3408010701120504b33900090a010c02ae01320e013004000502f00181300809200504ad021b000004e102060202020101021c06015f01190402013c350a010401160504df0218040201050230000567010201081d0a0701020109000602b001080701011e0504d902080402020303760106183822250a0e0504d70201010103110953240d0260051b010e0504d12e000703ad01190601433a63180908000503d4010601000a3801070e1203020106000b02f1010e0508040401220504c1021401010103011100073c01030d08040b05000802b901030113151e0504bb0215010103010e000601dc0108141a0404010101090701070403021a0504b902140006028d010201011e0201430e0e1e02013e1b2701160504b30213000004db021b000501e801053c01065301054e011a070603000801d101011608040401260504d902215d03021e400d01121808010c0504d7021501010401010123000501b50101191604040402021305040304011a0504d1020814000601940101110e014e0f020111087f0801140504cb0208030102017208060104184440010e210008018901010102017103050414086709070108060101160504bb1600054b010601170903020408080202020505080404030302180504b9020f000004d5023b130d02020201020f0e01010c0504d1021302220159060119014f13250c0504cb024402010345000560010402010101011d0a010201010204010102040402010d0404040701240504c102080401010203691007190136301008010305120508000004d3021d431f0877022001080504d1021902030102010101110f081403220e0504cb024a0102050102020101030201260804040407071601010101180504c1020700000b03010501040701040608032a1c0611030e2201140000000e02040203070203030301020302191a250b0c070c060b011801ab00090d0104cb020104001d0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block55 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block53 (.nil))
      13 257 0x4d90217030306000501d401020401010201030425370302010120010702020301011e0504d70203000004cd02060204080b0201012d02018208191b02771a200d020101160502000004c73f00121e0135140101000004bf020107000a01ad0104c502031d0102590708183c0e160908100e0504c10217020401f108040401080504bb0205180b5d050101600a370a0504b902160101040201390008220115020909080c02060b0804051a0504b30209000004bd0202030201021c00090101011a040201590302010118010641310c0301200504bb02141800081001030103020113070b020103010205010204060604070110200504b902051d00170101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block56 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 2012 0x59502060c0129019007092402553c0222090202100502000004fb1b00050601f30100052001e7021606023401900325086354010803010e0504e51500052101df0100052101d9020a03000502f7010624310107020114110d100b000502e101050ebf01010100050efe010101001e0f91014c0101800f3001484505220b020c0000003a010503050403050105030230011f06090a130a09031628000501010609d501000005930211060005420102050e1017040202011607041205058d02080402011a06491501012039190f1001040704011405058702020803010202126b03770c0f0f010e05058302060202020214040b5a0303110f4037010801120505810203020501020406661a514009070162000503870106010103000505cd0106520806010751192b030a000506c801eb021a10015e020e01154a210c000501a801e902150a06020301020320081503020f0803020314000503830108010005039901130e420f0e011f3f22021d020c000503830104030101012148010808040102018010010803040115000609ee010402040204000720011f120404060107020808020203011a0504d70213000506aa0108059001290404060205011111160504d102190c03070811020708040405011d03021e000505f8010b0e7e010111050b3c2420010c0504c1020b02020202040320601108040330390701070301250007068e010401000605f4010118085d0201081127312807010d00050394010d020204040005039101032005100103060005610110080403000603fa01b30202000605db01071b05421726391a0e101001120504ad10000505d8010102433d033f38092009080b0c000508a401a30202060305000708a701510c020111083739120203011605049d0229000004f9021c0119000504cc01260f0402071d020e0504f702010101125d121f01301b181c0119000602e601040616070e030807000503c1011f020e0504e90206050d0e58020402011f3d061e1805020101120504e5021e000705cf011c040345140422016c10050b000705a20101010117090151040407060b0e01601e01021413000503800104060e0f01030203040808020c000603c50101140504d702030404020a000501f2010201000a02ee0139010007270115030200060395012401000506de01120b0451080708184002241a0c0006058c0109059801060149080a02020a0f070130302001180504c102190e1c0e0404041b000502d1010608030503050005018a010502fa01110301020201110f4905030c0101014040110808140504b9020602020402021f0005079b011f015d020f0b37301c0302160504b3020c0406011902451e010c1461110b1e000503c801ad02190404000602c4010201191e060101060407010706010101180504a3021f000004f102021a640310010807302709051b010e0504eb020f01050132000602c3010f140217020201010e030504030301011a0504e9020a16000505bf010201000604f501050284010e0302000502840101100106040500064801240504e50204020202120c03401801060111060207710e0101140504df02091f00050286016301150403504c050e0504d902150365145f26071202080a0504d70201050101012100073c01061b05040809010210080a000502f701031c0504d102121b0d0a0b010d080e000521010c0f01100504cb02160900084301020201030006029e012001000502a30105040807030500057101220504c10203030208000566011e4c080c031d3f24090807040104160504bb022414000a0f0103040c1404020103080007039a0104080103040404030108240b000502880105030102020306000701b6011c02010a0701070402010a080e021c0504b3020a0615000603f201021a074e1101205c0421120504ad021b10000703ac01e5020c0c040006740112270502020304080f01120504df02080407051a0159022440160b100c0401100504d9020925000701e501171d0b03000602b1010701070801160504d70209050101110c5804071d034323130701100504d1020426450114071c044818060b0f2c000603f801060100050c010501f10109310119080d0804071504020203010c000502e30149120202010711080d080401010203211011000501e601040100056b010553010c5407040201204435040401180504b90204020101204801080b03011907601908100504b30213000004dd2b00052201011e021d040006018001040100055401140504d90217030102081b06130d000501ea01110a0204011205070005019b0106020203000501bd0101110f5d02011d02013828190602180504d1020602010301020501021c0006210118080702040005040101020401030201130d01220504cb021d030512000501b801011e010604040301070103010101010504080b0103011e1700057f010103010203031c52040406204f2a010305120504bb0202091800054d01120e522f3e1a290e0504b9020f00000107008104d70207021c075906010c05080760051301030401120504d1020c02451c087008041c010a0504cb02150101020101020329040404044900050c010302040701040202020101010102200f000557010223440d0822043931070107010305100508000004d502350301030201210d080405010109010708040301140504d10202170658022738280c1004010c0504cb0201010207250808070903050c01010101100504c10207000004cf02195e02071c043e220305090807010e0504cb020370001f0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block57 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩,⟨521,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block56 (.nil))
      18 212 0x5950203040206000533010a2603210a02010101110f080702160f00130196011303030300051601020401010202020202560404010101012c01010201011e170010018c011508070402010129040201be5b3602141507120031018d01059502018905000520010709090503100c0502000004fb0d00050601f30100052501e7020610060402031e1229040201060e140301010301140504e51a00052501df0100052501d902060a0603010201021011019408240f0190042c01120504d70203000004d70201000004cf02012800210101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block58 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨509,1,true⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 3267 0x5030105040005038401060b57041f060707000613fb011600000001040600066901220e68282f553a0208260201140d000a0dbd01ab02060104020607000501b8010220011f010504080c04140505a5020201021907592502421e111a000514b601100505a102170301020201121708080501110a13000601bb01140505950205020101020a000510b1014214030512692701120505930204020203011200080a8b011f02020708060402010116040402021c10000504e00109060203000502b201260408030809040810120a000604dc01670d08243b0a26190a0505830208020f000510b001170502510309021a073030200114050581020103020201110f4f020c140f3828090808062400050ed601f70205030105000506de014c080703000504c0011d3912330400050ad401eb022403000672010908f801050ffc011a1602000506ac010513eb01080701240504e9020909000508ba010501012047165b1e0a1801080c000504e0011c01011906720c0338200b0707100e0504df023108062604080f040104070104020122000614c6010615e0014c0202000503c5010301020006138d01031d040808071e0102180504d7020f19060179040132320f0a0203011c000504e6010b020111060901590601194709170a1710000515e0010708c4010808cf013402020202050006028f0108010802020301020204240504c1020602060402031a06090819000503aa01080b02000502a7010506a901bb020200050990010201000502f0012001510404061a0631410701040d00050dc501b90219080e21050103080e01020e0106010312000502f101b3020502040106000511c401120c540c0101120d027b0203010d000504ca01450408020204180f15040e0112010204100504a3020601010202031b00077201264c080601407808011605049d0208040406010c0d0363662e0e0c0532000005a7021104037905021f482a05020401040e0505a50204020102661304140e631c030c0505a10201110e015d061c014b1520010c050595020a11160a040405130b0103010c0505930201076a000805ab01621b6312080f080e01011405058d0204071d02520804021746083b01010e0505870222000505c50120510609112f381d0c0e0505830203030211000605c601040351080505000503e90161110b0401180505810204010101030f000508db010a04c301270402000a12d4010e030503000504bf01050ca201f702120f07220709070f11010a0504eb1000050dd30101010005059001490805080101203e20050e10160504e902110a0202042d010419000603ea011804020404000503c101070402000563010403181108040600050cdf0109080f030006079101102b035828302124040304010c0504d902170413000508930107068e011f02050401070704010900050ab40106040204200504d702220f080620010f0a0402080e04080e0504d1021c0005058a0104060108175e02126e0111040c120504cb0212000504a00101130402095d14070731301110120504c10212000903da01050a01111a05010404030201011d041a0504bb02060301020366030d03042261100803010422000603d1010e670b0805137808080301040c0d00050a880104040202040711140408040b00050cf401170100050aee010504ad020901022003450c080402011009074c250f01120504a3020c031f0149080804080c0f6c090404041005049d023131000606fb01058b0201070306000501b3016716061a033e22070005038a010587020e01030621401e010112501e1d0211000503ea018302063a09160107140102030a05058102080103011500070bb1014a140101110e41290807040401180504f70202255108060120551408050b0c1f000508e30107031d0504080707000501c1010815030300051701e9020804020203710d0220380d01100a1e11000604fb01e502090204020303020407150b0e070402020321120504df0217041b000506d9010101000a0494011d01010a040301040409000504cf01200504d902510806031e0410010405011908010e0504d702060b032c110b040503090f010c0504d1022d04042c000604a3011709090807060101120e01140504cb020d05120005048b011a4f110612083730040c0c0b0005019101c10100060cc001090199010502b001190703030007018e010706a8011204040405032a0504bb02020b04080f000573013e0211010a05000509ff010506990104040404020203043109000605d201090a01010202160504b3020b080b010101011e0b020a040501011d0301120504ad210006038c01061a580925013c2410010404030401140504a3022500000b04020402021d000605ad010502e9010602d801252d06020405180c06010622000000150d0107022f01900208285a0c2a2e02011021000909c001058302100804020101291508100d000605a1011005058102060600060bc80101041d54092344180409000509f601f7020e04244529126311060801010c0504eb02040203154e160401011908481a1f210005058e010507e7016c050c022040241504040a0006058e010801000863013907220f050304030180201c0401160f000502d5010401000807a5012315020202021103040403050c000509e70118020116030710090202081c0c000506fa0107080202690f0f0c060d0138281008040411000608de0112010203020106000803c30120110a0301010d040404050101011c0504cb0211010c0304190c080404040305040810102400050595010d01091d040807040201040e020b010f0005049a01bb02140204000504e401010102000809b80115040b0101010207000704010504ad010508c00102090103012e0504b902050b000502b401234a2a48350b060005038701b3020605080603010223180b000507ad010316050104000501bb01ad021f03000707ee01f7024603000807ee012601110802020306150204140504eb022a0c02016a56182302040a0504e9020d08040202140c03110e010d080405032f000502bc012d030503000a04a201210603080806010504080d01021a0504df020713000704d1010601180805040804040105010d040f01180504d9020d060204030201260408060402020105010307010602020202021a0504d702150402010121061302020101030e080401020147000602b0010107060204071721050101050d100e0504cb02130206020101020319071104040301010109080b0204160504c1020c011d0349080c01011608461c220e0504bb021b02430005048901020202140b0b030104040404032001160504b9020d0216000a05b6010504fb0105058c0104060701070500050396010504a7010501f2012a0504b30219000004ef020302021e4d2e48250c100a0504eb02060204077b160e610408040c04010e0504e9020202031d03550802011d4305131f0901100504e5020c0444000604c701051801041302150202040108000503d50123011c03000503d501010202020111530b0e03203c1528060101120504d902150304020101021611080a01020113070701120504d70202050101010403020120520807203c081c113f00056601d10205080401010202011907510e150b01451b19030316000703c701070100051a0111080601510807190324251b1a07140504c1022105010301020329100501010808080103030101140504bb02080602040740390501013c042a02142009080f01140504b90217000004e702100502037e02164228110b050c0504e5021e01010660000a02e8011c0201040d03040104010101110c02010101200504df0217000503b501120806015405070b452010110c0301140504d902040711050a531e472008190820000501e4010901000702c201040201041c090804040201010c000502b801080705020205000503a701590101010400055b01030d050408080101020c080c040d000501d801020101120208560d025039180c0504c1024d04010102040501090b092103110f0110051000000203063060250b2b057b0f1a19040e0000001f040c040203020119414200067f011018030302011607000902be0104e502100505000665010501ca011c01011005050007028d010d03050300054901020101240504df02010309620e0718030501810a0504d902060204180a0301823e33030c010c0504d70204040401010101110806601a0745130820013c000501910107070803010500061c012504080e110c0600051101160504cb02010501010103020c000a01010140250c0b044040102c051c0504c1020d00000107008104df0202010301020501020434100101010504070103090301160504d902030501030201120f1d0101110306020101010102140504d7020a08040201120a055c020101205010060b10120504d1020602040601110b045607034023043901100504cb0209000004d3020b02030201020301030201011f0110030203010301010101040d070701011e0504d1020301a400250101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block59 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block58 (.nil))
      21 155 0x5ad02020a0201070602023101830209011e0901b215020101140502000005a920000506018d0201000005850208010202030d000607010201020202020101020201010c00050b01480903010402010101010123080202022c1100052c01f70100050601f10100050601e90100052001e702150303020a02080404020139011b04072b06120502000004df0201000004d502012300270101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block60 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,false⟩,⟨509,1,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block59 (.nil))
      21 142 0x5ad020a010301010101012f01872c0c6133041b0f150006270105a902000506018d02010000058502040202012d0182020b04111f5c34022b020101121c00053b01f70100050601f10100050601e90100052f01e702020404030302040202030c00050901515709070103020101019e3a301004010301200502000004df0201000004d502012100270101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block61 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩],511,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block57 (.cons fangEightIntervalAt467component_01Block55 (.cons fangEightIntervalAt467component_01Block54 (.nil))))
      20 121 0x4f902281701161a0b0e080806280105020101100504f70203000004f11d001f5601140508080402015604180602080b04011011001e550104f70200050601ef0100050601e30100050601dd0100050601d50100050601d30201000004cd022404080190020826024948092304010e05021a00250101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block62 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨503,1,true⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 4659 0x5cd02240400062101071e9301031e15040402070a0503010401031c0505c51200061fa701050b9e01032018020400051401110101060204060006088501bd021303000504e20113170807050302041407100505b3020a0f04050a090f09080c0203130c0e1e00050c810104041c0454080405140a304c030101100505a5020614031c0b151a000504a101020f0b0201010600060bff010902020006129b0105028a01050289010d110803000720ba0107010005029601220505950202040414080601510606031907423a0510050593020101041d000c04ae011a01000623c4010101000614dc011a010101022205058d020a000b1dd001201108010d010907010305160505870202030213000710960103140a1104040402030e100b000614f6010d0106010105000816c901600402010140320e09080c0b000514bc018102150204000513d7016d08030102202059080006088c01f702010701020600051f94010201590420332e130b01040b00051ac3010a0504020405000602eb010d0f17040202032008000617cc01090801030005109e01071b86010e250203010500061fa0010404050300060cfa01e502160300071ae901051ae40105199d01300504020211080401020a000720a601010704020105000506e4016b13023d061e05130504140504d90e000501f7010619dd0102421b1c074f2a0304010a000510b201090c22520f1f013e082201070804040f000610b2010901000505da01050ef2011d03510c200241023f09000517ab011207080104000609ae010818180701110808120504c10c000605e70103190601450c08072030170d2a01020f000517af01020204030400050eb70107490809040500050eaf016011040408180504b9020401010d000b058e011907040204000c0fbb01010702070104060005129c01032a02000510b401060204010101790501011f471a1107030211000517ed01ad0204060201040700050dd901052004080309021a08000503f501a3020200061ec201051b49019a170107020e05049d02130101010113000c06ad010c018f010d06020407040207000b1eaf010712f50107023805048b020806061c580d0101101051040b110f0110050489023d000005b7020b23000510b101061f020710020201080005148801090403160505b30204235d1c07431408011c030214000505e60115060204041d1307000503ce010604080104090101140505a5020d00050aea010a09d20162170402012257271d02021a0505a102030812000504f1011f4a0f04020101203c2103061604011605059502240201011808051b00050ddb01010503020d05000501f101059302060171010c0817023d061e210c05058d02021902022102131b0005138d01100801080400050abf010b180f4b060f116d180b0a0505830207020212000815ee010507fc010b120201170406000803d001058102100400090d8f011f02090c040302010e0804040103180504f702191400051cc50120090205010b02010a080c040c00050ee1010201030300060501060181012c02020404000508aa010510910104030103000511f501010201280504e90207080101040d00090385012604080604020101190103020c000506de01e5020b08040201011c4416080101190760020f080701140504df02020c01020320000509b1010221160804000509d1010706020006158001d90203080202020208000716ec01201802000504f20101020401180504d702160a000b0fde011f011907080108010302020202040e000516f101040100050580010401000510ae01660102000510f3013c3504040305000504df01cb0202000502ed0101710803031a4731040404030c000614c00104040202031907510c03190402390d1b0f0a03010202160504bb020b0805071803512c0330300711040401100504b902193100050101090a84010507b301040404040601090807091e0504b302020511000705cb01160802450c0404060120404001160504ad020b0a0201010a13010349080c025149020204120504a3020504080405010202012009080c01010402040701083e00052701050a8c019d02230204080f11070815081e060c053600000b040216000714ec010809010a06e7011b152b04012506030103260b000805ae01b302040103010a01894e1f02110f010c0505ab020201041c5308061f3d24150a01010e0505a50227000805c201610b021e010230410f01120505a1020402030f5304170201110e3132160702100505952300050dbb01234005140501011d035c041904041205059302290502021e0504041b0006108e010a1203051205058d020a0202037108071e32210807170a0e050587024204010402050123000512e4011c04021c0108100402040a0005099f01431204270d0804030201080a0802040210050581020a0a05051b1c0201180104050c0504f7021727000501fe011702065a1c5b21100e0504eb0247040f000515f0010304290308040407110703010201020f000505920113080a110c090802090123010c0504e502019201035f18120f0107080a1d000511dc010810f7011a0601580405000503e7010b01023c350f011a0504d90b000501010705db011d024713042002013c2410010b04011a10000509aa0102020203000633011713110202012007000609aa0101010203000f01a8011428021d0405000605880108010404020500050aa10109020200051d0107200200060588010801000b09f3010205110f0904040404050119050d00060feb01bb020a070107030101010a000610e101040702000507e5010301010300050c9101b901000504c801110e01510508010a1738152f0302120504b302030608040404350304020202110105020405120504ad020d010101012f000a07b2010812e401171802000b04be010908070300056e012c0504a3020406000565010808e3010e1c04010305000607c201050aef011e05049d02330000130408040c0005028301030b44060e22030601010114000000100903010203030304012d03018e0101147c2e022f01011627000a04e40195020d0104000911dc012117040300054f01060103020418050593021c010101030f00057a0106018c011b06021d190403021805058d020602040202031106095f21400717220110050587021108040722020d04040601081003023100050cc4010583020801030600050fdc014f04190112010c63020f0f0114050581021a06015109050101950b1b000604af0122020203000702c1010201000d058f01190601060400070ae2010501c0010602cb0104080200060be001360504eb020902040209000601d601125d032e013030110b030a0005079201e9020200050a92010506f6014b06080304110f5709110b050c000506f7010406640b0308047b08210a000506f8010f0202011f4a080f051a012060010e00050fef010701010604000703e30174018c0110130d0d0202140504d702051202020101215d203b2008110c0301100504d102060103012800070afc01020107100f0408080202031c05180e00060ebd0104040203000656011e1805020101120f010900050ccf010b020101310e32030c791f0d08140e0504bb022414000804d8010505ea010502e40119030101010a04040404040202200504b90244040115000508cf01020100070e9a012e01020504000707eb0111070203000602ac01240504b3020f08020230103c06013e026815040e0504ad020105011b000b08e0010601510a04000503870107304f0300050cdd01a302290000110202020105020c000808d30136200208250a03160000001e0e0201060201010114000501d0010503ac01302109030201180c0606011e0c000906bd01058d02140400090bf4010e190d080404030504080502030203011a050587021704020602040720031305020201041103010528000503d901058302010804031d60067a100d03010c050581022d0e015f01120b463d011e000502f4010c18250103080b0208000709ce010301050300050ab2015b020201061a02030405030d0c0005038a01021202000505ef0103036e080501011405063149030302100504e5021400050da3010401000906b701211702000606ec010a0f0105031c0600050aa1010507dd010704fc010906af01202504080404030700060abb01d9020808020604020c12051d010111090602100504d70208040620410903050820000503c0016019070104000602d70102040203000707ce01090907010e1210120800050bd8010603ac010704b0011a0c04080b01010106040701070601021e0504c1021209020301021b00070783010a2f0303000508a2010c020103000507ba01bb0203030b0d0109350303011b020c0504b90205080404070e30010a01070704020201100504b30244020102012d000805ce010d0802020b05000705be010501c1011501000606a60101260504ad0223000004ff0206060178071e3b0a251a0a0504f70206120c560505233e04220c110c0504eb020c052e000802fa0129080e0a0807040308000501bb01e9021b020804020202120f09080a0e0005049801080601030005018701e5027d08050601018b040408010a0504df020605040202030119000504e90103201901031408050102160b000507b601300d1903020106110601040b000508ef0104071108040201510f1108073c0c2108020e120504d10217000708f90120430e05070101140b40330f0c000607c8011104040300073501090802060101020318070101160504c10207040404010102340e013d02012c144018270101140504bb020d052c000701a6011c05400415040201110f0181140504b9020b1200070393010507ab01230204080a02031503010403011a0504b3021b00001c0103010501040502010420000501c501030103012b04010109060405030405010504010c080c0501040402022c0000000902010607021a1801850605213f3e4d061032000908ab0104f7022e0107060008019b011f130f030e08040301140504eb02270402010113000501e1010502bd01231108040804080404020202021c0504e9020213000501a2010504fd010308020402020406110c030b0005018001e501000502f101020173043b010f3b05410e0504df024410000501b60103020103000601da0116040408010106000502cc010101000601ad010504da01010304082a0504d90202030302020e0008038001660b050303020101110d023030200e0006049e0101050201010106000601e4010514580f1904033c42010a000705c701050202040203010308000506af010f510e01110e720808160504cb021501011a074908082067030e08031c0009049801060202032049080a02030f0a0740110e2101120504bb02040201031b0007058b0107071012020500060580010301000502ee0105049a01b90217000004f10204020a0008480121060f0202020202060408060c000501de01021c0504eb0208040201017603070b060e640e070405100504e9023f0120110c0205050708050127000703a8010701000904e501220f060402160507000501b1010503ef01df02040501011f014316071902043928071712000501ca01d9020b02060500070481010c050f090806020202130504030301011a0504d7021d03020101200504081e00072f01030204080701020202021a0b0005049a010601b601021e20071008060005038c011201000501ef01030801010201060005028501040e070701510f01a1140504c1022d040404042e0607040101010110010e0101120514000004ed0228000603a9010501fb01491502017c1610120504eb02011564030102124b2103180404010e0504e90208040719045c0501011d3f071d1308030102120504e5020c210f540c0180030e080304010c0504df0207490005018301120e5707233f06172401100504d9020510000901e601270908040406050104070104040d000502ae011c0504d7023b0202012005040503040f00066a01090808081405000501ad01060204030419075108071907431b020d0e0501140504cb0202090201211d010111010206022500052901120504c10213000004e70a00062801160b20030d080601020e0504e5024804020105011400066b010201140c0211040208000501bf01011e010300056401df02080406126d0101196116010403090e0504d90209110806015f01110f3c1c290c220005760108040621090802020402020101050104080a1200051701180504d10202010301020501020406011411010102010102040101020404140b0301011e0504cb020d000004dd020205010202020101020317020740201c04710f01140504d90211040202027d03120802053e221008040401120504d7020f030302030103020101100503040201011001040301020101010111010704010301220504d10207018600290101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block63 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block62 (.nil))
      23 164 0x5cf0200050601b90201000005b5022106020a02080901013a130806020101190d070101010101180505b3020300000597020e1b051a090a054917010a3600051d018f020804080404020230070185040304121e7719250a02140502000005811e00052801f9021402010902010302010101020101012b1f030701060202062b011a0502000004f12300050601ef0100050601e90201000004dd020109002b0101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block64 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,false⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block63 (.nil))
      23 154 0x5cf0200050601b90201000005b5021f040a000739010302010131110e020f0a240201160505b3020300000597020c08072d037b12012852610f08010e27000520018f02060103010204090102040701030201350d0b050a04290801180502000005812100051b01f902042801be02065a600e0b0e08020c0502000004f31600050601ef0100050601e90201000004dd020109002b0101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block65 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩,⟨503,1,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block64 (.nil))
      23 160 0x5cf0200050601b90201000005b50205030408040407150a10018a3001bc030405100505b3020300000597020f0103040204300101b108019502111c0301103800051b018f020d04020101012d0190020130303b272b020101120502000005811c00052401f90202050301010101011917018d010101018c2c08111f01140502000004f31f00050601ef0100050601e90201000004dd020109002b0101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block66 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨499,1,true⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 5696 0x5088401e101000625a401221f0101020f0902050e0505dd02010205010313000628de015c01010121380a1c041609160505d7020f0712000704cc011a061003000508d1010207080d0305000507d60102060200051e010505ee014214070201192751010a0302180505c50211000a19ea010b0101010a0706000503dc01050de4010101000503ad01200505bd0203020700060dc0010512bd011b06130204000524b001010806011a0505b302120407060d000602dd01130e010711050307000607bc0107020214080403510b041a063e041e1910000517f401a5020203000a27e40112030e0d060500051090010b0701010a04011c0505a1020e0701021000062901065902000502d10119075d1301070404080006179d014f01000708aa010c150211060406000573011a0102020218050593020a00060aa5012a08010d0109070108000509ce010605cf018d020d01070103070006179a01590402000526fd016002170300050281010587020504000d1daa0105109901040202000524de010705a0010520ac01080100080387010607eb0183020a010205000602de010528f6010e0101190423600116050581020d000715f8010706b801170a021b090a08060102180504f70203020412000707df01140d60010111082759060a000518e701eb01000519f8010113710f0867100f01010e0b000523ab010507c5011f441b01010150410107070b000616fd0106060402200201510f1f3138090704010311000712e101060ef7012c040206040406011701070101140e0006219a010201000810bc011705530805011e631801040b000506c801d702470201010600124701050ddf010805011402030600070be7012801000506d901010604020121420f0a0202010617020160021b020216160005178d010401000801c7010501c0010713e30111050803000527ac010201200504c1020f010b031d6003203828111200050c90010501e901bb01000d0dd5011618020204000a15d1010617ac010d03220504b906000505f801030100063f0140012908080601621e20190701180e0005129701020602000522010506a1015d03110c01023e3310160504ad020b0f000604d3010509a70108069f011b02020904020105020900051ab60101040204070108082a0900050cc7010a0cc6010608a601070e0202070406000a099401061dad01080b0202012c05049d02080f050c080402520f20204609120e05048b0201080b0201010a15442600051ef201217f02000503be018902120102040807000506ac010512aa012c1f020102040600051481011a0503fd024506000719da01d5021702030500050395011e0220030707010103040a000614bf0105cf02000606ad01060cae01080df101120402000515bd011a0505c5021d06000514840103140c01130d0101110402010108140505bd0227431b1e01412206110a0a0505b3020a050425000519b30114160d04040201061a01120505ab02120462080423510d1a090a0505a51d00061901120c0351010601071a063e22021708140505a1021400050db00121420f080403051401461e1b080d00050bcb01110b0201122202040616040202040e05059312000712dd01074908090303025a22021d040c0005068b010a090202040005049001230f070601010600050d9c010587022d04010600051fb20101290806090702080404030202010e00051087010d030503010201041b020180013e142e011005058102190c03021509050402060c050e0c020326000517da010201040300050ac30129480c02013f012f030e1c250c00051ab301020204077f011f4c0629020301010e00051ab3010901020204186f0a4627090b000513aa0104e502110404080301010132050502010b080e13000717ea01190808030005029b0112170803000509ff010615e9010301180504d90207000906ec010635011f040603000a0881010504af01040408240504d70209080404020203151004080804121002101900051aad010601010801e401050702011e026011100900051edf010601000501b701640e0a010419073c440900060be4011504080c1b0107090a09000501a801090f040300061bff01bb020404071f4a080404041d0630122e080103051215000517ee01040202000506fe01040101190601401907190601601c0401180504b3020903010319000516d901080694012306010300050ee8010871011d02010101260504ad02080d01011c0103550427301937010e0504a302070204022100080ec90107200114050616020202020800060c8f011022020005069a010201000a08bc01110f510802020319062140110801020102021e05048b0217000705fb0106019601120f510404020207000501e8013c1c2107011e050489023f000005bf020804022359071f3d3409010201040e0505bd0218030403110f12030405011205060401100505b3020639000918fe0104051e0b0204020208000509ad0111090402021c0505ab0208040106140c42100a041901880c0505a5021504090e1009040424000517b9010712010304120505a10202020c00080a8201075301080ac4012c02020404000802f40119020201032a05059502041803231907050903040301031700051af9010593020006068a01120d5309030201193732160405120e000709f8010804c40150010601010302070005039e013831080b0301011e050587020c000603e201020c141e04070600050ef401081205058302020700091991010504de0137030103000611ed010601ea011e050581021c6908090303110f6908010903031300050e9e010f0100090be301250402000603f0011501020104000602cf011c0100051696010909cd011b055e0259200107200900060e9c01210402000603f401051b050408020b01190900061aed01e5022e015b02234b1302050c050601040e0504df020a16000705fd0121481503600519231009000516aa010401000609d901041c56040402011e32301908140d000516b001040202040400062e0129090103030106012109000516b001050ae00112060e01110404061b060a00061493010101000803ef010713d70123010005139401011f03051a0504c1020d0a0005029a01250304080404160d010101020c000505c801020100077e010502200302040600060de6010311070104010207000611ca0115040806040242040510060b00060df601b30201010601020108000608c9010303014009080607010111080760031e1c11000605b2010603e80105012a080602100808030401140504a30211000505e0010815f301021e08040202040101090008089d010e030104030103052605049d02040104040412000608cf010a080b03015f414021140538000005bb02190461130e016510050301030c0505b3020f070103010202011609120b2e000505af010c0e02140505ab02030900060cf7010f59040102114f190108160405140505a511000508cf010701c0012c0404040404031108090006079c011a0505a1022c02011b06040104080a0201010406070110120505951b00060b90010617fb01067f010e0804020106040202030a00050e91010514de01090502000507c6012c050593020217050103350b000706c401150100061293011405058d0211030858080c1a7904050a05058713000513af01073201110609510c233c06100e18070c000608dc011101000505fd01630a050e206316090e09000504a601010302000503bc010808a90120110e090108080601011a0504f702110805051511040404010302020312030408120504eb0215020101052b000502d0010506e8010801000507ea0107070107040201031604020201220504e9021802234b100202200130320e0107050422000510c80102060603000509ca0118085e02213e22110f01120b000512e70105139401226012080770010b01040a000514c401090602000701e7011f1f0102011a0807000514c4010a070103000605ef01080a07081805000601cb011e040200050bf001040604020201020f030c601f0140201f1000050b8e01cb0209080b01031104050f080a02031e0201101300050bfe01040302000509a4010e4f030804021a77080005059301bb020806120f512806491809040408030401100504b9020807020f08580e011d022140041502020202120504b3020604050304040304022413263a000508a301ad021504080404070818090b00050ce1010d0503030103020308000504d4010307040202040321601f0438102108101005049d02350000059d0215020105020101022300050aeb011d0d0803010106000607fd01011a050595021e0103020a000502960114171401030316070112050593020f0701021200050285010f2204040301010700051183010807011804000504c301070101010105000507f9010e01540b011f311237060216050587021d11000512bd011d0309080a0500070e87010b0201021605058308000635011e0343160719671005030503011205058111000604cb012403510d011206093e1210040d0808140504f7130005039e010606b501120c02520b010101120408020170010c1000050def01eb0209040404132b040202011001010601030302120504e90208080202021e0401430e0c233e221903042a00060a9b0101040102020223110d010a070107010403011213000511a2010501000607ff011e0349040408061110512c040c000507ce0144020200080ded010502e901050794010d0102010400070dd9010711060300060fa301280100050ec3010101000807d801010100090cbe0130010200051097013108040201710804020121110d01022a0504d102060206020406011906017904033e12101108072700050498010502fb010701fb013d030808050301050109000506f001c1020c14080660040b5d35010c000509f101110100050dbf0138040200060e0105100c01120504b9020202020c000504b901220140030f07071e62081801140d000504a2010603e601710802020f054d062c0c05120504ad0202071200060681011001080751080601114d22110f01160504a3022b0000170606060402311a100201010108111201040101140000000203020402030304020338000502ac010502aa01040327032c03012709011e0b000501010603c701000005930204020112030d590711036c110f010e05058d02018543042051020a1409070a050587020f0402020402012f000601e901020c2302060501110e010218050583020503040315096303110f3e3407080e050581020b080401012345150619077808010e320006039e010702060204000709ef011f011b020201090804040403010d00050a8d01040501120c020151080601190403302808061a011415000505eb010101000903cb010501c90119080200056d01060f03010601011e08000607f001031907420f030922013039070801020610000503920106020401056a080e205a180707020e0504d902040369080a020308090e0120263b0e0504d7020c0201032a000614010509c9010201010d0c0d06000603b4010101020007029f012001260504d1020f04040406080d04080207080402020202022101140504cb02040406011e0259020201011e03550b21100504c102010c0f40030a03070101050141000507ef01bb020902020402020309000501aa01141f0a0201110707000507de011801000505d90106020503000705bb0120090a060400070bc801080602011a0504b3080007088201130f44160202611b2404100504ad022510000605a5010587020704000503c301250615020400052101030702000506c7010583020402031e024716084b1e2e050c050581021401010101120f560801214018190f011025000702d901050263010a323c3508050101010d000504e6014d0201030201010208000501ed012101000501a6010418040704000604e601070402000907af011004100104000502eb0106040810180504e502050602040d000548011907510d02712e0700053001df02070101030107000606f8010419070c0d071807020900050aa701110e014c050e01110e01303603080d01100005028601d7020200050581010609f2010a17170402021d0102090005019101d10218040201020302090006560102012f02050500054f01030504080605000607a701220504cb0215040101010c155a04010140431e13000504ea01051c010503cc01330c241c01340c4018190e02160504bb02070413000707010601d90105049d010f0504080c2003011c0504b902050e061000060299013901000503c7010907010b04000605bc01b3021f000004ff02060804067d04110f6a070b050c0504f7020602040301030e0308075d03110f3c24110b03022d00050693011d0804020213180104040d0112100e0f000504ae01020602040202234301106c380c0005049001120504e502080307000607b7010507cb01071a0504080404060109080b000507ad01050683010119590401070201653b010c0504d902030109130007069a013f020101100902030102140504d70e000501d8010603e401020a0351080403110c73010b010d00060783010117020601430e0c0319461f070e0d011011000502a901040404010501061d0e04040501011804030101140504c10216040a185e1a650411100a0504bb021301290006038b0119065c05091631141c10080b000602f201b9021900000107008104f702020602030105010416076015087b0405101d0005029301096d0120110802020c0802040900050196011801000503fe01060204180c03590403112f33091213100504e502041500093a0106141603000502d50106019901050407010b020102200504df021e0303200504080206030201040e0b020102120504d923000901a7010707051904080707000518010604080d040005018601d7020d080103020121190a000504fd010b0d01020205000703e3012401090101060107000804b001211a01020211010801010202021c0504cb021d4c01070803040850390707011f00060291012104040204000501ef0120030e0406051c0401120514000004f502170402020301170006028001010f1712040202031009030201021a0f000701f7010701a7010501080e030104090103010204010102040401010121200504e9021b000503c50101110f44180201011f01630e0205040104160504e502030102190005038c014e19011d481b1d0408000502d701055701030201010714040145140402207d0e000602a101d90214020105000537010601e6010b0b12040404020204040211010704051e0504d7020420580d011a06014305180418030101100504d1020504030102050102043c040501010504080a3c0006029001180504cb021902214503090c01015f1a2107010e0504c10213000004ed021f08040202012d0802270005770101030d090404140504eb02080201027b07120b31232d010c0504e9020204022152224e1a041010010c0504e5020906020427110506020106040701020204030302140504df02050804071108075f012020231d041b02100504d902190401220908050304060608020b0201106c0005018001060202020101021c580305040201910404050301140504d102080401010101710701030201203f050a070c1c030101160504cb0211000004e10206020404031f4515020918013b390f01100504df0203120403010204030a110a0504d902200804020101180402010110010205016e0007350111070601021c0504d702020302010203010302011f02030e04040402011901010204180504d10209000004db02032e00060101011c0544150301224032080701140504d9020b0173160b70150501020a0504d702052200310101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block67 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block66 (.nil))
      27 147 0x5e30200050601d70100050601c10100050601bd01000506019f020100000595026b080208020204011000052e0101302108030101010119060a0501021c0502000005871600050601ff0100052d01f90214020106030201020302010202010e222302060202190c05030301011c0504f70203000004f52800050601ef0100050601e30201000004dd02010900330101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block68 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,false⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block67 (.nil))
      27 127 0x5e30200050601d70100050601c10100050601bd01000506019f02010000059502130c043f11050b0a020101071201090601050102140502000005872300050601ff0100052101f902640b020c04571601010c050a06030c01100504f70203000004f51c00050601ef0100050601e30201000004dd02010900330101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block69 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩,⟨499,1,false⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block68 (.nil))
      27 148 0x5e5021f0208020101020101161b5805020101100505e30203000005d71d00050601c10100050601bd01000506019f0100051e0195020b04040404367a050f02315c32131f01100502000005870201000005811f00052501f9020409080408020101046601200305010202020101140504f70203000004f72000050601ef0100050601e30201000004dd02010900330101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block70 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨491,1,true⟩],541,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 3349 0x150a0203000603d8013325010502030210060c010507160000000a060303040203030301020305161a25060103012505020102022b000b0fdc01ab0222030405000508b30109151a2204010e0505a5020611040723190102130902040c0505a1020105120551120651122e10010c0505952c000615b7010421421c01011f0140061a1d04120505930209020615000604ca0105034336670f020c04120a000808c50127050103080701010102080403050f0110000504b001030d06020205000603f701150402050d03010408000501b80118050583020a05030102050b00070fbe013203040709050005079b010218050581020d120c03510e1a02053e041c150e0e0504f718000506d10120024a080e04180570090a00050b9f01eb0213020f2f0b0101010b0e01020301100007159701170802000503a001032903052b030207000508b5010e010205040005029e010824020005059601030101110c050600050ee70116050101760603120f3e1b0711070801100504d90215000502ca0105010418050504080804100803010303021100050bd40112040103010500070ede01140d1b020c0807030202010b00060ee101190203010400060487011b081d140a0606000511c70106040200050ddd014a1321023e0b261101100504c1020a0410000601fd013947010101641b192801120504bb020a022351080202200261090601010f01100504b9020e01021e510305071f3d0f151f020e0504b3020f023900070baa010301032302040404030507110b02010f0005029701ad0202000611c101057201050ad101031a1a0301020600070fd001031e0504a3022f000005a302080401010111000503b7010502a30121201b0303140505a1022002030d000601950132030a010e040404030900055b019501000504d8010108090e014019040319076018010305140505930214020103011a000507e501090b86012103080204020600050da801190100050abf012405058d0204070206020a000607a701180f080a021b040302140505870201071000050101052001490a0a02011f017c01041605058302071000080db6010604f90120010504020501070101020b00070f9b01052205058105000607ba01061f010368050107040207000508c3014f01011a0504f70217010301010d000805c7010508bb011a1b040300080b9e010701030203220504eb020e0e04440e0e203130050b0808010e0504e91c000608bd01050fd7016505080d010140510d0101010c000510c3010d0204020204070e140f0a000509a001051805120400050ef301050100050c830129040403000501970105030407010706000504d2010501bc01d90100050ace01031f014a0a0c203f31040404040d00060ce10119010316036403020f0f303020010e0f00050cf1010807205b041a060171080204020e0504cb02080e35030417000603b6010204070104000566011401000506fe010404010112080462110f441d210e0e000507810102040403030e0c6201041902393c090202120504b902040218000610b9011c04035108071d3b201906020404160504b302140315000508a00105089c010501200504080600050d800108030202011c0504ad022b00000b04060404052a270504010103190b04051e000510d7010b0903030201030700070789012f020180102f01a91603160b00050101060398010000059302040101914f04101d0e01010a05058d140005170106041606601a06313d0f01020c00052a01870100050cad01050202040229040425030e05058302080402160f590601110e01400f1119060101210005068a011520431b011e033c2202090404100e0f000508e4010101000608e301180151040d01015f2121120504eb0223051001030201211804020104011a031f00050ce20105140638040202011009040102010e0504e50220010416000502ee011904020111050007099f0106040806020202041c0504df021f0203030201010234080a0a030502020602120504d9020c0701032800050be901074a080c144728190403010b00050b94010620010601ef0166080b01021a0463180104040c000506a601240a010204020600050da60123070803000501fc0119050103000501ff01cb020404274c1201110f314504080c0504c10225080101020219000501ab010501a001200d08020207150406021a0504bb020c0201021d470e09027d24010c0504b9020107040124000501d001500b01030205000601c70130331d01180504b30223000001070081058b02020101650b0a0505018d0801080c050587240006049f011f4e1002011a0234121e2110050583020302010119075e67160f0e0107010e050581020a0a0101110d62110f3e161508080305100504f7020639000d03bd010702ef011b0b04080405000508d8010a080403010503260504eb0202030302100005088d01650d0704020101110f6b0e03030101180504e9021a01011d03510b03213c0925140101012400050abe0104010101110c02014d040f021a244021100504df14000601ed01140e01510802190537210f100801030401161200060aca0103010203000501bc0107430e030804580c2c0804050c00050aca011801064a080806031707303b09090301100504d102040201041d4405080d011e02013036160401120504cb021203012f00050a820103250408020204070905020107060102180504c1020416000506fe011e0544150501110181030d100504bb0210000602b00127530602246111020609000501a801140504b9021f00000b01851b1f0148480207150705030217000602f301630502040203070203060406312b05051907010514000636011a01000a02eb018301000708a901017902030101190204720e02120505810246010301020217000501d7010803d7012011080205110701080005049d01200504f70220021e0906020e01071504010c0504eb0228100d03020704040a02230122000504fa01240201030105000502a3010501b8010504c2010e010804070401070006360104010103000507a80103110e01012e0504e502060801030e000608a80151030a010160031d19040301160504df02050c13000605d101021329040305040806040204140504d9022908060204023236380316090c0504d7020f0424000606f801061f020b030b030108000502bf01080f01180504d1020809000605ef01195005030c02203130090701100d000504ea010a08040402011d0359041c5b1c110e0504c10217140007079b0150040a02015013191d08120518000003090607010325060190350190121c0101011000000004080428000505f30107560101012006040107120b000907a10105810202040206000503d8016e0100055001120c022060011407000502aa0105018901030f0c020158040201011f4021100c0110000703f8011601020006068d010701e7011e0309080806060408040403030d0005019501e90208040205000605f50146011302041c35400c0401140504e502265202080411010a0401601102060701200005029e0113080202010306000747010510010501df010d030503000701850110010704030101280504d902071606271502010101050407010706010101120504d7020a01250005059c010101020300055e01054f01180404140803020101011e0504d1020d032440090808071f01461a1e011d000502c001cb02020a13044801080206040201045b21101001120504c10215000004f902270402030324000604c60101011e010b060807000701e40111070404011e0504f70208020c000701d0011263050621302305190f01140504eb020c110f5905010a61161c01040c0504e9020609030401030103020111080402010109070107040201120209010101021e40000502c1010701000502c601631c041d5311180302100504df0202060204020201011e0201510804021203080430143d24000501ca010804380f31030504032b153f01101905030b0302140504d7020310040201010202102f01040607010701050102140504d102050101010402020201110e015108630719041b06140504cb0213000004ef024e010106015600072f011908190501030f0604020301180504eb020402021f5d1600051d010f205d020101100504e9020c070d0007028501150c0315040201040d05040305160504e5021601040a2e040403040f0e040c0504df02250404230404010804032d000601d1010a07010b0401160504d9021b080f16090812020301080a02010201100504d70206010104260151020607140b017102060701120504d1020f000004e7020c3e00054f010202071c0f0a04031110100504e50e0005250105010204030201011c040316050101130204010102041a0504df0208040201050201030102010103121d040403010216040503180504d90206020202010102140207055a040201110f601e010101160504d70209000004e102041302015d00051801130820010102120709120504df02030102030201021500090101011f01040d0804020119040102021e050400000c0301020301030101b0086b48302e090e030112000000140602010102010201972801011d125c30240f0301144000090d0104df02010400270101000100
      (by decide) ⟨270, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block71 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨491,2,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 297 0x5ff0200055c01f702010223080c018d03018f263308010c0505f51400052501e9021506020a020808032f011d0803030202010414090302030302031a0505e72000051801d102030803010d290101b6096160010c0505cf0203000005cd1900052401ad022e01030204020105020102021b10062e010514010b0d161900052201a50100052201950208040206020101022a0194032f01018a1f0c0903121700051d018d020100000585020809080201bd2113025e32170217010e05020000058302100201020501020403020102030103010403010101012f0111020503020701040302012d0401260502000004fb4c00050601ef0100050601e90100050601e30201000004e102050307030207010702012e018a05030901dc0801030114050221003b0101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt467component_01Block72 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,2,false⟩,⟨491,1,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 298 0x5ff0200057701f7020c0102222e0d0a1a0b0201020c0505f51200053101e902040204050600053201030100070101057101130201210a0201011b0e010b00056001260505e70400052901d1020b020403020104020301010202010301021a0b0d012d01011902070e01011e0505cf0203000005cd2a00051f01ad02060a04072d0201018f011a6e3819110601101400052701a501000527019502090704010101011b1469190801030101300191041401130401181c000528018d02010000058502350407040201012a0621080202010112080404010303010303021a0502000005830230056f120d01962e02141502020c0502000004fb3e00050601f10100050601e90100050601e30201000004e10201151631010101030219040b03020e050219003b0101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block73 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,2,false⟩,⟨479,1,false⟩,⟨491,1,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 283 0x5ff0200056e01f70201070402012e0201018905012a0106642c2e010101140505f51b00052301e90207040205010204080402040203300613080a04012c020201180505e71e00052501d1020402060204060204010102010102250d011f0604030201220f011a0505cf0203000005cd2600051c01ad022908012701121d08090610011f010e1100051e01a50100051e019502750408020c0119111f080f11031b010112000620018d020100000585021304010102040601c02b0196110f050304051a000518010583022b0402024a0808040204082001010301100502000004fb1a00050601f10100050601e90100050601e30201000004e102730a0a030102022d2e11000501010103100608030c011605020b003b0101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block74 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block69 (.cons fangEightIntervalAt467component_01Block65 (.cons fangEightIntervalAt467component_01Block61 (.cons fangEightIntervalAt467component_01Block60 (.nil)))))
      27 156 0x5ad020a020102307c0508040301a5100a031e11100502000005a91b000506018d02010000058502260b08020233071205030c01010327050201121b00053201f70100050601f10100050601e90201000004e7020103010205010204080206050101042c240c160f04060101180502000004e1022b03010202012d01022104040202160608080701140504df0203000004d502014800330101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block75 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨487,1,true⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 5181 0x70301050104070104060921072f020401010318120716000000031501960624018e32190c0303070c29000a0cbb01d70220590502114d0c16110d01020c0505cf0216040e2a04180005098f010207080a0501100505c5021c0201030f00062f012309080c010206000617f801160505bd020500061f960101400916010d100201601e03120d0005068b010201000c26eb01120e0d0802020403100101060402020f00060be3010101000501c901061d5101072334302009000605f70103030200080bcd01071b1203000512db011401030300051df50105a1021c20430e0c031f312d170b020c0505950204041600070a010f13020204000611d2010d010203000505f701070100050a8b010706ed010610d80108160107040500051aab01052184012205058d021b022148110a000511d1010e452d07040506000505e5011501000906fe01772106382117080404011405058302170502190402016020510f021604041e0008198601060100065f01230180301f2a0602100504f70218010f000506dc010620d70111110d080402020612040302030d00050bf601030100080bdb010512d0011a470c030005038c011e61021010011c0504e9020b00050bf4010508ad01021102020205000611a501010100071edd01290202040205000518de01011c040d040005078401050103080804040700070be8012006522f303b0508010301040e0504d9020905010203021700061ccd01140c0903000506b8010713f8010404050204000610f9011d1101510820062129170b0e060d00061ec9010d020d040c540c0c163f1c0618090e0504cb020504080c230c09021b00051da0010a04040300051cc9010615ad010c02150c4908020b0101020f0e0130301f021213000615b301047008026c12030c041804010e0d000515c101010106010305000622870101035904206c080808000514cd01b302020005049801230602000514b101130704020103120700050c920108070103000721a4010a0204080405000615c501050102011a0504a30205080f115d100101110e013e2209081800061680019d0203020105000a0b8901050102000520a9011608070302041a053c000005d3021601010612000502b301050596010402010110080600051b91010d01040404000902ae0105cf0203000502cc015e031f520a071703050e0505c5020804180180650a120601080a0505bd1d00051c9b011d0102421e0f024f31080701100505b3020204780f021d5e1507080a0505ab021304060119051b060601030809032e00090aef010705d701180807190f080503040203140505a10203020119490f210e3e20050e090303012000050aeb011401000506f30120420d020c0101120f6012070c000719c70193021d4c080c010121441c020e0109021000050aa6018d020e08030500050ce6015d0215710d0106000506be0187020b0206050006029b011d035906120804033030110804010e00051be4010583021809080401012a08080907080103040501021205058102041b00060dda010a61012604080a0205000516ed010601000606ae01051bcd01f7020c02011904035d02120905640d01100005179a01eb01000506cf01020100082001200d08040103060006078e01080100050af6011701000605010602b4010802ce01210e070402020107000501b701030401240400051ed001050da1010810c20131010005189401130106010302030108000512f90107010006079501061ded01130706020f05000507de01011c0201021c0504d902010b000637011a0601400912010201011907582801160504d702070216000517d6010510a101520c1401800500050bfc010612ef01070de201032302000619e20112070601010500050af6010404040601101042020d08050121382c0d0a0204140504c1021900060a91010d03010a120806000502fc01211202000505db0107204908020c120c3b280a00050eee01100100050afa010514e6011108040349080f130c0138390903010110000511c401b3020200071198011f5e02011f01302b1608060b000513a001ad020604060206010209000607960103020408080501040a080a000503e4011c0504a30202040208000d09a2010b3104020a08040408000502eb019d023b00001601010b040204351b0a09041616020110000000080b03090303030221000507a901212424010505021400000a00080eaf01b30208030005109401060b0104170501150306000507b601130601030400060ba701ab022603000a14ef01130d10010903140a06140505a50d000a1acd0107128b011c0100060bc001010301011603010701200505a1020e0005079a011b05430f04000506b0011f3130030115060216050595020f0e00060aac010601bb012003060204020404171001180505930210000615f8011e5620611d0904050e05058d0202020410000803b30119060151080106190631212b0103011a050587020a021600080780013b01020006690105138c01031805058302031c010430040103020f000505c8010f0100060d91010c0202012043010d0805022060110c010102121300051094010605010805f3011d010b080b0101011a070a000604f60108020529080f030d01030104020d000503c201050d81010601000501be0111180200050abf0101020116040602140800050584010402040104000903ef01402317040101403f192107011a0d00050d930104020203000504c30179050250143407010109000509c5010d0e110f411d0319074f110405080f0f00060d9a010a021310520b03600c052f010c0504d11000080cbb010709fe010f1102150405000528011008010302031e0504cb0211080f20090808091614000517ae010e0504c1020901050209000b02a501230608030305000610c0010e010200050fa001bb020805040404040501011e0704081c040807130006059d010802010204000816e70107150b030203010208000716d90102011c02010101220504b30b000502d6010a0501060e8901042304020505000703bf010a0807050103260504ad02040602050103010207280504040401010a0807061f000512ea01a3023103000711d601ab020402017a0204041607304008040110000509d301a50204050121441505012001421b16090401100505a1020c01110e0154090201110e4120110d03100505950206020407110e01481502012040021e0418030101140505934400050594010804a101430b0f01010181100804051605058d021c0101010515000501010702fb010504080300050187010a08040404000503ea012205058702110606012e020b0c000501ac010c0100050ba201050402050105000802f301320502000502ea0111070402031a050581020e03020101110f510d0101110e3d241104090102141f000504db010301010304000501a1011d0201011005000510bf0101110107080500061099011601020504000529012102110a0400061c0107080200050e9b011a0504e902010307000b0101070b96011c070f020d211a07000604c101010202000501af01030100071f012216380300050eeb01405f1a07011e0600050afa010202040202050007018c011f5506010512018701080a0005109201240100080ea3010603fb01130e0504080806010504080604020201012012000507fd0103040200050301080eb101420f02010404020201031a0504d102070107031300060b88011901000503820108040602140504cb020803031208075d1b4a3707010c0504c10249040101011f000502e60107370121090806040203150404040b00050882010d01011c0143110d01011d036004051410000507af01b90202020205000603f2010201000904de01300804020131080301020165180201112107050301280504b3020d0603010202120e520a020311030b3f221801032e000503ac01ad022d0000059b02030102030201020310000709f601130d1504040008018a01050da2010202220505950207000503a7010617041504000505950104190301120505930210070101020e00050fbc01040201050c01070700060c95010e070402031c05058d021404010101120c600102110b010330220e1b00050dd80105870203000603fb011f43170402101150022f0a000503d1010601000909b501030d1c080602020700060a8b01040809020301011e050581020803020610000543010323040300070fa0011907020300050992010e0c112d030b0a0404040a000503c001130402000503df010e0d061804000578011d020201140504e9020d0204020d00050f8f01110b051c040005029601040808080400050bde01090f8d011d024a08020a0101011d631001020504051a0504df0206020402012449082a0401431d10080103051229000503d50111040601146b016a16180404010e0e00050d84010a03a401116d0319473108070800060be00121040405022504040404040208020401060104040701160504cb1a000703a3011c025e040101120806313009080b040f000603d6010402010104000605a701031108075e011a0463110a030c0005058a01bb0202000b09e80112080402015904140c0201441c1d020f000503b901b9020200050a9301011f441d04193b281e0102100504b3022700004a0b06052608022803041c04060c0e2200070e85010593021b02010107000503d101090990011a06150404080408070602011e05058d021801045d021a3730130706010c05058721000608c601110c4e1113492810010b0510050583020b0812000601a1014001220190301b030110050581020602040403194a160402140c6110011d00060ca601f702010201710a2452010e210c0005038301050402000719010e190f0c0201011f03120504e902230110000605c501050490010101270502060600060781010504070107030101010201240504e502170412000502f7010705ac0120190200050af601040404040303021c0504df020402030302110007018a011b014b02080b020101811f0101180e000505d501050a98014908060204051e404001100504d70202060201010223050c180005059701080d03010400073301d10208020605000504960111030a0201e1040d0c0301120504cb02210202040723020403050b010101050d0404030224000503fc01c102050d0107010302010c110201110503011200053a01030204080e05000502c801bb020e010c7102011c03461b130e0c0504b902210000058b020202010b15611f660c100a050587020f010803010101010633040201190103040112050583020402054200075801261006040318040101010a000702cd010302020005058001140f540c110e72030901010b000507cd01f7020b031d2221512c2351100a0504eb0201011d540807110102084321201e000607f601050402000509ed010504810103240b06040202130c0201020c000502f1010a010106040007049b0101200e0a0105000608ab0108081803000506c301090f510c031c3415011a210c0504d90f00052c0102010007089d011f080908010306000604b4010703020201011e0504d7020f040202040731020204020301120b051b000506bd01036a080206224e170d0308090c0005059d0103010203000602fb010102210504080901021301020503020f000506d5010504c1020d0103010202011f016019046c13040110051c000005891b000908a7011e0252080501202040211205058702010f0a6005010a16610b110301010e0505830224090602040406342a000502fd011004010301030301011605058102460f000836010406181604030104010101041d160e000802ac010601e3013c01280d08060140314d0201160504eb0211000905f80106011f01050206000604ee010601eb0101040d0404000502e2010502b0011006010704000906ff010520040808061108070101180504e502230404020501010104020242010c010404040202030126000505f3012d0a0104510c02120f4b180e0705030110000503d4010214075903090758071d030c11010e0504d7020320490801020c0c1440201e01020e0504d102040103030102071c49080f110905013e2b0701070405160504cb40000604c0010603c30105340124060403000504c101030201010d08040700051801240504c1021b00000107008105810202100006050103010203000701ce01051c030a06020600051501110404040302220504f70a000b4801031a0604050808030201120b020101011a0504eb020d0301010402011c000802fe0111080402010a07010704010b000503c7010a02020101240504e9020a000603a10102020202200606080b02011901050102160504e5025401040303041b0704080f0d080202020204120504df02430a010730000802a401140d1907100107040401160504d90207010103020112085808030201051b611107070223000501a4011302040104000503e7010219081702050101110f01140504d1020102011d49080408076040010c0504cb0213000004f502291d0307031204020214070701010e0504eb020e010610660187110a01050a0504e902030c5305050203091501810a0504e55900057f015d03071f312127040800057901df020804040101016405051101134b1e2302100504d902270125040802050401010101090403010c020101140504d7020802030c070d40110c031c471d031d01100504d1020f000004ef02024c0005018b01072f011906601c441d1401080701180504eb020401011a620202011108671c04010e0504e9020202010201020201012c000601f8011c0401590501110946043e1a0504e5021018160704010101051506020c0504df02100c0102022a08042900064001090808050102140504d902140201030102050102040202031c080401010102040101020404010106040810200504d7020d000004e7020d03033900061601012d0c0202140e0101120504e5020906020301030201215d010101193713110804130905160504df021903110b0103792740030e020a040e0506000021060407010405010202010301012c1f050605051919160000000d06030702030606020101012a060523010601062803166d0009300104e50217030102020301020101020e00050101010401100c1902020211080403021e0504df020314002f0101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block76 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,1,true⟩,⟨487,2,false⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 266 0x601000501850106890200050601ff0100053c01f302190300051d01031a031401220404061a080503030401161100051801d9020804040401051b0f3001040103220a031200061e01d50100053d01b50247012539010104060e010808010303110006019e0105ad026b08020a020602190833080407180a0208010202140505ab1b000525019d010005250195020906020a020404020206011a33080818150301031405059302030000058d20000506018b02010000058302020604020101020210000501010130721c30037c40030101180505810203000004f71500050601ef0100050601e90201000004e7020a040201010101bb012b08494b181104011005021c003f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block77 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,true⟩,⟨479,2,false⟩,⟨487,1,false⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 273 0x6010005018f0106890200050601ff0100054601f302030901030301030201012c047a07010c01011a080b03306811181a1d00051e01d9021b0205030202020204050101180a0b032f01021a1104161900052201d50100053d01b5021d050902040302014618021901080a0101010201140502000005ad02290a05302f0811050401080301010101100505ab32000525019d01000525019502080402040a02040a0233140d010a0201012107091405059302030000058d20000506018b020100000583022302040c0408020401161a15100405011919120505810203000004f72400050601ef0100050601e90201000004e702050b010101012c01037b14012102080195032e1205021e003f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block78 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,2,false⟩,⟨479,1,false⟩,⟨487,1,false⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 262 0x601000501800106890200050601ff0100053e01f30208090202010130018f2201990501110414030401121700051c01d902280402010507000501b201010201061a102b0a2905140b00051c01d50100053601b5021a022a0183040f3101940d1008080c0502000005ad0203050301023101823d51221e2c01040e0505ab2b000527019d010005270195020804080a022c0764250403230c5d34041d05020404011605059302030000058d22000506018b0201000005830202060201030808020203302b260304060102120505810203000004f72400050601ef0100050601e90201000004e702030103010101020130018b052b040182130d1e021205021f003f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt467component_01Block79 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩,⟨479,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block74 (.cons fangEightIntervalAt467component_01Block73 (.cons fangEightIntervalAt467component_01Block72 (.cons fangEightIntervalAt467component_01Block71 (.cons fangEightIntervalAt467component_01Block70 (.cons fangEightIntervalAt467component_01Block78 (.cons fangEightIntervalAt467component_01Block77 (.cons fangEightIntervalAt467component_01Block76 (.cons fangEightIntervalAt467component_01Block75 (.nil))))))))))
      19 8458 0x1070081069b021a03040702102707171000050bbe010e050693020404140d540704150836320e0208020510050685021611041d00052284011105120f1a0500053f990106810203000511c30143170103021201080182020b0005119401062b8a012708080101050005108a010103040503140505f5021f0151010403190c3a3a0a050c0505ef020613041e00052bbf013607011207020204100505e70c00053aee0104175809030319075e0418040c000711a6010201000538e1010526e801170404060110010108020a0006129201dd020200051cf501200e39250c15030c08000519b501020202000632af01420f0503041408690e0f02140505cf0205100402234817030e721e1b000629dc011302040204000602b60106039e010807180404000522e9010537b60101020201020500050382010d0402000514a40106259801120d01021c0505b3020a023e3608040201403f19290c0505ab02081f0164154e1d051b040a0505a5022900050ad7017206050201112f2f111207070c000637c4010d01000506c7010a0bea01210902021c0101041809000519c5010201010204000629cf010301130d150202021804030108180e000619bb010319044517040320540c020f0d0d000610e0018d0249080d0616040b08080403110e021000053d99010538bb010817b501180609080b0206000623d201021a050583050005179301011d540403010601110c3b390804030f000611fc0102050202020406000804dd013504040101110203040202041a0d000508e90104030203000612aa010101000803c40124020f03000738a701eb0100061aaa0119500808010302216010010a010d00051fb4010508e101020202000812cb01214908080202031109050160110d0101011c0504e502080a023440010b0181021f100101102500053183010704080202030600071fea01051d860110080f011605000529e7010529ac01080391010602b9010309060206040107000829f201053601280504d70208010902021e0201790461040e0504020216000637a0010608f901053d87011d03420412290600052198010501fc010101000a03d6013205040208040806040101041c0504c11000070ac1010635da01320602061101040301050a000630fa010821cd01274b060d02204016290101120c000521b601040502000514a1010c03800101060200073adc010f0b05200504b3020309000529ec010501b501250100050a980103100d0104000629d101080d01214008010700061b8301204d1311101206000521ca010c22014908080402611108220c00050895011201000529e701080e011d02560406011d4802191b0201031212000509880106010106010106000733a70110045b01020106000503fa0102017c02031e06000509820106020402040006249801510c02011a0561110404080b000529e5010204040300060df9012e04380804010304010101b90801160503f702010215000806c2010b25013d033d01013a57210c0301200503f3025900000687021b021800060eac01090287011c0202110c030218050685020c0d00051dc9011f5e0201021c5f15080402011205068102130202051b6001020180021c000722cd01f901000918e3010511a001050eda01110103030108180505f50216070103031e040f0804031901180006219901ef020f0404000b04e8011b0f0804040401040f09000710ea01e7020401021f43122a023f031720050310000528a2010c0204010303224f09062008183e023c10000510a101dd01000525e7015c09040101113f480402020b000610c001120202031d542f51110a040d03010e0f000510d001040d0f510869180e080e030b000510d0010f0201050400071a87011d1a040101120707000602e3010535ab01bd0100063194011d0b07060405000513a00102020503000508c901160100092fe901270908020204040e0607010b000502f3011a0505ab02170407000613f7010508dc01121801070d120c0104160505a50d00082583011905070408060402030c0508060d000515df01a1020200060185011d5c04011f02391a0e020f0e01010e000520eb01010804012001710e401a012202030e000510c40109080802021d180e0808010d020d000620f1010d0100061da70140230e0e7e031c2001020212050587020a05080101116d010120380a3604020320000534a2010f0802000501cb013e023208063a46221d0101120c000510c2010634ae0101011e020902060604020a000519d8010f01180504f702060800051ef1010a56010b0101011f2140020f0806010f000634a4010502020404031108055308180f521d090603121300052181010708080104020f231003040701010c02011212000509a701060100087301650c010804021e0238410404160d000510b601082f02170101020211010e01010e0504d90216160340090808071d03421c041f000532e20104d702150101010108000518ab010801ad01220f0d0104000626ca0104d1020b04020204097d08712302040c0504cb02060202170011010106470108040203000520d7010701000610c7010619f20101300504c1021207000818f4010503c20116051c0404000632cb01070404011c0504bb020602060c000531010512bd010704140e015a24020800052eba010508db010310104208100501a20c0504b302130210000522010904cb010512a4010606d7011504081e040007108901064e01051fbc010e01310e41201904340900051481011c0504a302130107000a1fba010521a301040304030005038c01060498010633d90113020407012a06000518dc010515010d18e1011a1202000a14de01010404030202012608000508d2010801010504b701045c2037301902020103180b000508ce010613c70105049301050d080202035e0101116f1e02011a0503fd02130006059a010b140142170202021e7b050b000519a60103f702550400050fd301120b01021a050b110203020e01070603100505f9021e010518000702ff01030d032e020e0c05120505f50c0007058d0120500a05011d03380d061521120505ef021d12000526ab010101000801dc010c01120404020107000512f0010102011e0505e7021d040403110c0311081304010106010502011a00050889011401000926e60104011c0609080408020a08070204020f00060889010305020202031d460d0d031b0520322f1000050889010504020201020107000566010630a4010119060111070403080005029c01cf0212170202220a0c0900050ef7010e03050407010600060fce010801000501f2010529f30102190730122e080700053501180100052be9010502ed01081106440e0c03120e205f02120505b3022d12000862010729f801100e110604000502fc011b02041c0505ab0221010a000602fa0117081109050d010101010a00050fc0011b0202000e19f4011e02090404050005028901080408070801200505a10204090d000502ee0108200128160119040302160505950b000502d3010301000f29b201370402030c04010803010103200d000507df0104040420035d054e2f0d040e030d0005188c01080302000a21bf010201370103010600052dac01050b8c011c050587020b06000907010e0afa012d02010504000501010614c40104070104040005128a013005058302080d0106300404020110020511000601c20105178a0181021908080611010f11080302010e0c01030301121500050f8801010100082deb010b041101050406000602f8010222180300050f9401050302000615c5011e0704080b05000617e1011401000507a901030100062794010701010508dc0114040501020104010309000611b001070100060ff5012a0100050f8e0102010005079301120f510d01190533133d0a00060793010302040300062a9e01124e050c08067f021d030a00052b95010606010819ca01061eba01020e0d0804070504080f011e0504d7020f1a0649080107052144360106010e0504d122000510010201000519cf011f030f0e0102150402040a00071f8801030402000562010f015a0302015030190404140504c1020804040402010c1102015d050f08076019050223000817f6010106021e5e01011a361b151e0201100504b902080a020201110e45121b0f304110210005078901080f1d0342170403196711090302010f00062bc201060204030006029901130d54017f2c0410080005189101050100091ba501320f310404000505bb012256271a04041a05049d02050404040f000511da010b014309080a02021e6309080807011805048b020415000509d8011858080c143f1c1410010b0202010e0005189501052098011f015b0202010c11540810170c000610a2014f000008011301a2080101012e56391c0b020a01100000001008040606260f018c010306018a1a0a0c032d01122d000a06f301ef022413100d0600050daa01010a0505e705000510c6010403021b035d03140c40201c0203120505e3020a01030117000606c8010201000507fb01110a040a0701040700050dc80105dd020b0601110d46150601110f2040021e12000617de01080100050c81010509eb01051ad4011b020109080c01011604030103011e0505cf0206100c01192601010d0e02041f0005109d0171090301011f4206033502010c0d000510a501030201120d530c02120f3e1f05100f1010000617e2010802cb01031d010300051ad301020111050309180505ab02100c000811e1010701bd0111060403000521dc010e0906021c0505a508000703010709f8011f130c0300050ccb0107010202041a06000510a3010618035905011e02013c190b1f010e00061df701170711040b5904010171060c1e0d000617c6010a020803010203140c5d010121621a051005058d0215000502ab01214e111a7701010a020201100c000523de010f010707160c0415080007038701020102000507c7010c1c06014c0d0612010d413001100e0505810249080b0201012002090e1d000502d9011f010203000510c1010801000502ec01204510040400051eed01382819030005148801eb02090804000502af01712837300217050108000617e3010509c501190850010400050bb7010b076f110f011407000510cb01010604020101055b110a021c6719040f00051f9501df02040204000704ef01080652080205114f1f12010e01160504d9021207080c1a090b0a041b0005169a0107080e02120504d7020309031c48010c0e01019a06010c0504d102041c000611a20169080906113f141b010e030b000511a001cb0100051de601030801896f031605030c0504c10204080d01130b03050417000502ff01130804030105000610f501010100080aa8010711bc01401f011f01601e03180504b90204080c0e1107020408050801041e0e1c00051eac0102060303000518c301080402647706100c020900050fb601ad0100055e012007510e100a6710030501030c00050f8601a30206010105000507c2010608cc010402411004000704e0011904451c0220012005049d020a01020210001401010510d80115040703020404040409000a5a013001000510e8010e010613074903050f651b1c050e0504890247130011010108118a01fd0100050a8f01061a01334c023e3c061f120e02140505f902010211000c07a1018001110807601f0700050bec01f5020201011f4717031e02301317240f000608ec0108010303000511e201520d0120203f030f0803040b000608ec010f060200061fb701110c0311040005049d01021e01140505e3021b02060b0005038a012001010a080404020209000518f0010403010403011c07000510950103110805010a060208050101020e020e01120505d7020e0302031a000701aa0101130204040212070402030b000508da010801000502d70106140403510805621e120d040c00051c9d0101020404140c540c1408473001010807100505bd021716000817f20103010006209401160403020108110908000516b60111020404235a06021d0140192002050110000508ce011c01071703590401011e03421c02110c0103120505a5022104190007038d0119070908080c0600051383010103010318050005108301010202000502fd015a0103021a67020e080401010201160505951200050dd801720c01010140300907181901080712050593020804020819540801053e40211f00051c9901051f9d0119651b04452f0107040103100c000508ea01040100060a93014a14010120203b03022112050583024910000a0180010514ea0106180502061c160700051092010701000507bd011d0342130405000510bb011b02402110090502011a0a000516d0010201000812fa01051dfc010e05040804000818a7011001000802ca01240504eb0211030302060a000801a401250408120e020204030302180504e9021111000a10850103080914040802020800050fb0011402030105010101200504e502020702020212000d03980108370105040706000503b8010502010300051bf901080206020101021211450c0d022030302001121300051bfb01020202000601ae01050101200d0206040401010604080d01021a0504d70225010302021b000b07a501061c8001110e110106040600051ad0010504d1020f01030405021d015f054e1a161b0204100504cb0205010101021e000505010611b301051ae501040201060202070108000515be0110010603000509d2012a01000508bc01054201057d01057b0123020408020204170503010302031e0504bb0203030216000907da01072b0a04050110010701030b0005019c011c01000608aa010608c0010101010300061b92015906126e01150407000519b901b302020300090fe6011c06431704010101203026260203180504ad0213140006038d010744010c0bda0107090602060500060890010504080c040500071bde0101030103000503f20107510f110804332010110a020c000506b0019d0202000801010f02f301050eaa010703010204000e1afa010604080404050201360900050f84010401000b04e7013a053b03010101340d312f1b0203011c050489020103070108010102237b0233210f10010f01120503fd020601020301080302013400060ab901060b09070302040808060120011c0503f7025100000107008105f3021c00056f011f1a06030f010a07000501b001ef020204040005059201176005021906013e221d0a000504c90105e7021204000501bd015a05203f132009030301100505e302030611000604e8016c051b033f3107070800050f9c01dd021d02200c08040b0907040a0101010e0505d702471600062d0101061109020409080807080a030408160505cf02010705011247180a0a0d0f010c0505c5021205042800050dda01182811070405000716ea01140505bd02070404010102231a0503160402030e0505b302310402021c000503e6010e180101080619100505ab02240201010211000807010a06f2010b0100060495010a080703000511f901260505a5020b060700070ee701205a03021209063e1b06130c010d00050ea901a1021d0404000502f501050b070f09080d01120703020414050595021613000608be010806015f010518037d01010b000506c901930206020303020412016d04237c04010e05058d02120f04040402031e13020404051123000616c701050e9c01870204090400051e010757013301000512ce0119040203180505830225030b000a06cd012102190403020d0604040301180d00050de20104010303110b570c120c033e22110e0005118f0104f702460201020108000506d7010a16a601101009080902020101090a000513fa01eb020f710c01071149161b0806030c0504e9020214000902d1011905540e0119044302300708160504e502011200060790010604b101110f0504030506000612a40116040601011e0504df020a0203110e5208061e33131d180101020203120504d9020307080b2500051383011b120902021906000506bd01140504d7020606000901c1013109030104000506a10104080c0301180504d109000e07b9011f010b02010306000603ae010674010103040701240504cb020f0602020220035504041c040241022e040d1c00050db10106040203000611df0115050b04080b0409080f01140504bb021000050bc0011904035e010102051603401e02200e000613b00102020200051397010316010105016004019d100504b30e00050681010507c20103110c02015f125b14110d0201160504ad0243020415000806fb01120e1003000707a201061183011304081e0504a302040301020c000607ca01031703010351070700070eab01304907011c05049d020401020408060301020320021102040501161b000706f301031a05048b020808030201010514060149080f1906401e1c0503140504890204042100051082011d02015904010101110e4c151e0201160503fd024b0000050619000510e8011f106c01233101c10e09000806f101e702030420075d02163b260812010f010e0505e3021500060a9c01490a200c024236090e0505dd0202011f035e021f4111080a1703020101100505d70204020625000507bd01120f1104230201010104120505cf02290501031c0b080d010e040c02020e0505c5024723000502ec01050b9701080b870105040807030203090809071e0505bd020112055a6e120d02090710010c0505b302080402010c060c03510b020101110f6517030134000606a90113080202032c010804040507080d0102100505a5021401011f440e6722040d152000060c940115040202011906015901061108273c06180712050595021b2201441902631b03100c0103010e2600050c9e010401000901c701020109170906020408000b069201190100056d012405058d020906060309000605b70101820e3828200110050587021206040110000605de010709ac013207010302110806031a05058302171d02600112640a021d01010c0505810201050202027d050f0b491e1001070801100504f7020d04020201013a000808ae011209160e0109080d08000501fb01eb0219080803010101031e112107030102021013000506c60105580102030203000702c0011c0e03020102030201030a000502c5011008040401240504e502215f08060111056a02080e0404010e19000506b501010706020202031a060504080d0d00060bfa01050c9301190100083d01040d080402010604020501070c000504b10110011c0504d702020409000b06ed0103062a1905030c030800060ca2011504070107010600057e011f0b0b040103050f10140504cb02080f000c06b8011a1e0a040105040701090006098a0104c1020704060201040900070d940129080a02030908070601020b00050699010b01000504c90102780407110b343908080107120504b902050806140005440117095d5b24150808100504b30207010f00073e010415660150192708040104140504ad020403010103040601110f6050210c180c100504a30225000705be010905ee0112200703000609d8010d0201050201010700060bb2012601000506a5010827450c08071d034018080d0e05011005048b02020204010119000602c6016a0106010804037d140f0116050489024500002b0c01050404031b152f011713040102102400070beb0105cf02000501f401031f0152200b43022d010c05100505c502040213000506e6010509ad013001000704a4010c08010408031a0505bd0214030d000601dd0129080c0201020b040701020b000508ad01180505b30213030403010101210d000602f201120604010301140505ab020a090206020404021b041d160005410110090703000605e7010615020202033302040104010307080d0201120505a102060619000503af0115022507021a020201100505950209060201010214000c07c3011c0301180400057201110f011e0505930207040204020d000609012002100204050005069f010f01011805058d0208000a5401191a050804000602d0010908070602011a05058702090203030f000704be011f5a265a0b0c010b05140505830213020604022c0801031700057b0116020403000502960116050581020406000a08ac010f031a0408080501011f02160504f702020f02050402013f01030304080602020204120504eb02130a0402020404022112030402020211080539000502b301e902080125018001450d0e1c0301010c10000505d2010102050300060789011a1302020202031f08000505f701df02490300050d010506d3011f0c07040402020305040a00050783011a0504d9020f06040242250b0e43631c020c0504d702070402010106170201510c024140050c0c041229000505fb010201190403510c20470d2b010c000605fb01090302011160080501011e3215340202100005069801c102140300054f01070596010407330202020c06010110180504bb0f000503da010804ef010503ec013915020006059901b9020d0301080c02011808070a08060f0005049e01120504b302060107000e030105039b0120070202010104010109000605cf010211040407012a0504ad02070404040404033f01350447401c120b03010103140504a3020a03040602060301021c060f0d02081a0135000606890108280601510c0350170217100803050110053a000005cb021d020202011e010e08040501030708090601120505c5020704020533000604d901231108020203100503010a00053001bd02060204020214562a0f3f1e1409020302100505b3020101071a000702bd012142100c0101114739080305160505ab020312000502d2011b0551010706011f6c0607040401140505a5021f580d060d3f2b05031904010c0505a1022303010301020501020403020101132601350005038f010b0301011a0505950206120e4d0508040201110f3029180b0510050593020c20430f0c02031d015d1c080c05058d02031a4f080c0161051c09070804050e050587020203100d0349020608180f600218030410050583022d04040407031c010809040404020e14100505810250010403010302011101070402010a070107040101010115040202041c0504f7020402040190000601930103195e02041c46111011080701160504eb020d02051500063b0103200d08010302020804070104030107011a0504e9020b080204020204072d01070406010b0501070108140504e502050331000902ac010a029e011802220101010105040810200504df022908080720110804010101070a07010302010101140504d90202012b000605010501ab010526011a070703000801ad01020202010907010703010103012a0504d70201040315000701c201204405100302010181100f0101160504d1020c13560b080202144f220f0309040e0504cb020a07082800061b0101130d170202020101110c02010101180504c102010701030101010b1303430e2e413c010301120504bb020404040202040601150b1504040309080a020301140504b902440005470105130105010102011501030b0201030102040101020406011008060201260504b30204080404060c0110070e060202022301100504ad020101013400081e01081701010202012504080e0a04030104020e000601010102012a0504a3020806040201011e025e021a040142112807011205049d02392000230101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem fangEightIntervalAt467component_01Block80 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩],469,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt467component_01Block79 (.cons fangEightIntervalAt467component_01Block52 (.cons fangEightIntervalAt467component_01Block32 (.cons fangEightIntervalAt467component_01Block17 (.cons fangEightIntervalAt467component_01Block9 (.cons fangEightIntervalAt467component_01Block8 (.cons fangEightIntervalAt467component_01Block7 (.nil))))))))
    29 103 0x5810200050601ff0100050601e50100050601df0100052401d3021104080c0201290403018f011c0d672e02042d120504d10203000004cb1f00050601c50201000004c30207010704010101220b017e120101012d0301940d1b01041605022200370101000100
    (by decide) ⟨234, rfl⟩ (by decide +kernel)

theorem fangEightIntervalAt467component_01_closed : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨467,1,false⟩],469,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt467component_01Block80

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  change rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true), (467, 1, false)] 469 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt467component_01_closed
