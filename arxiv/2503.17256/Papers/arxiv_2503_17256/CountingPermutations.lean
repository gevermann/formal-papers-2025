module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17256.ParkingRules

/-!
# Counting Pullback Parking Functions Through Outcomes

This module formalizes Section 2 of Elder et al. (`arXiv:2503.17256v1`) under standard Lean axioms,
developing the counting-through-permutations framework for `(k, ℓ)`-pullback `(m, n)`-parking
functions and its specializations to `k`-Naples and vacillating `(m, n)`-parking functions.

Given a parking outcome `π ∈ mathfrak{S}_{m,n}` (represented as `π : Fin n → Fin (m + 1)` with `0`
marking vacant spots and `c.succ` marking car `c : Fin m`), we define the valid single-car
preference set `carPrefSet k ℓ π i` (`\mathrm{Pref}(π_i)`), prove its equivalence with projections
of the global outcome fiber `outcomeFiber m n k ℓ π`, decompose it semantically into backward
preferences `backPrefCount` (`\mathrm{B}(π_i)`), forward preferences `fwdPrefCount`
(`\mathrm{F}(π_i)`), and direct preference `i`, and derive closed-form expressions in terms of the
contiguous prior-car run lengths `lookRight` (`\mathrm{Right}(π_i)`) and `lookLeft`
(`\mathrm{Left}(π_i)`). Taking the product over spots and summing over `parkingOutcomes m n` yields
the outcome-enumeration formulas for `pullbackPF m n k ℓ`, `kNaplesPF m n k`, and
`vacillatingPF m n`.

## Main declarations

* `Papers.arxiv_2503_17256.priorOccupied`,
  `Papers.arxiv_2503_17256.carPrefSet`,
  `Papers.arxiv_2503_17256.mem_carPrefSet_iff_exists_outcomeFiber`:
  spots occupied prior to car `π_i`, the single-car preference set `\mathrm{Pref}(π_i)`, and its
  characterization as the coordinate projection of `outcomeFiber m n k ℓ π`.
* `Papers.arxiv_2503_17256.backPrefCount`,
  `Papers.arxiv_2503_17256.fwdPrefCount`,
  `Papers.arxiv_2503_17256.lookRight`,
  `Papers.arxiv_2503_17256.lookLeft`,
  `Papers.arxiv_2503_17256.backPrefCount_eq_min`,
  `Papers.arxiv_2503_17256.fwdPrefCount_eq`,
  `Papers.arxiv_2503_17256.fwdPrefCount_eq_nat`,
  `Papers.arxiv_2503_17256.card_carPrefSet`:
  semantic backward and forward preference counts `\mathrm{B}(π_i)` and `\mathrm{F}(π_i)`,
  contiguous prior-car run lengths `\mathrm{Right}(π_i)` and `\mathrm{Left}(π_i)`, and exact count
  formulas.
* `Papers.arxiv_2503_17256.outcomeFiberEquivPiCarPrefSet`,
  `Papers.arxiv_2503_17256.card_outcomeFiber`,
  `Papers.arxiv_2503_17256.card_pullbackPF_eq_sum_outcomeFiber`,
  `Papers.arxiv_2503_17256.card_pullbackPF_eq_sum_outcomes`,
  `Papers.arxiv_2503_17256.card_kNaplesPF_eq_sum_outcomes`,
  `Papers.arxiv_2503_17256.card_vacillatingPF_eq_sum_outcomes`:
  product formula for `|O⁻¹(π)|` and outcome-sum enumeration of `(k, ℓ)`-pullback, `k`-Naples, and
  vacillating `(m, n)`-parking functions.
* `Papers.arxiv_2503_17256.examplePi27`,
  `Papers.arxiv_2503_17256.card_carPrefSet_examplePi27`,
  `Papers.arxiv_2503_17256.card_outcomeFiber_examplePi27`:
  concrete `(8, 11)` benchmark example.

## Source correspondence

* `arXiv:2503.17256v1`, Section 2:
  * Single-car preference set `\mathrm{Pref}(π_i)` and `\label{ex:pref_count}`:
    `carPrefSet`, `mem_carPrefSet_iff_exists_outcomeFiber`, `examplePi27`,
    `card_carPrefSet_examplePi27`, `card_outcomeFiber_examplePi27`.
  * `\label{def:cases_for_prefs}`, `\label{cor:prefs for car i}`:
    `backPrefCount`, `fwdPrefCount`, `lookRight`, `lookLeft`, `backPrefCount_eq_min`,
    `fwdPrefCount_eq`, `fwdPrefCount_eq_nat`, `card_carPrefSet`.
  * `\label{lem:parking functions for perm pi}` and `\label{thm:counting through perms}`:
    `card_outcomeFiber`, `card_pullbackPF_eq_sum_outcomeFiber`, `card_pullbackPF_eq_sum_outcomes`.
  * Section 2.1, `\label{cor:counting through perms}` and vacillating specialization:
    `card_kNaplesPF_eq_sum_outcomes`, `card_kNaplesPF_eq_sum_outcomes_of_ge_ell`, and
    `card_vacillatingPF_eq_sum_outcomes`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Prior occupied spots and single-car preference sets `\mathrm{Pref}(π_i)` -/

/-- Set of spots occupied prior to the arrival of the car recorded at spot `i` in `π`, namely spots
`t` with `0 < π t < π i`. When `π i = 0`, this set is empty. -/
def priorOccupied {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦ 0 < (π t : ℕ) ∧ π t < π i

/-- Definitional unfolding of `priorOccupied`. -/
theorem priorOccupied_def {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) :
    priorOccupied π i = Finset.univ.filter fun t : Fin n ↦ 0 < (π t : ℕ) ∧ π t < π i :=
  rfl

@[simp, grind =]
theorem mem_priorOccupied {m n : ℕ} {π : Fin n → Fin (m + 1)} {i t : Fin n} :
    t ∈ priorOccupied π i ↔ 0 < (π t : ℕ) ∧ π t < π i := by
  simp [priorOccupied_def]

/-- Spot `i` never belongs to `priorOccupied π i`. -/
theorem self_notMem_priorOccupied {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) :
    i ∉ priorOccupied π i := by
  simp

/-- Set `\mathrm{Pref}(π_i)` of preferred spots `a : Fin n` under which car `π_i` parks in spot `i`
under the `(k, ℓ)`-pullback rule against `priorOccupied π i` (empty when spot `i` is vacant, i.e.
`π i = 0`). -/
def carPrefSet {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) : Finset (Fin n) :=
  if (π i : ℕ) = 0 then ∅
  else Finset.univ.filter fun a : Fin n ↦ pullbackStep k ℓ (priorOccupied π i) a = some i

/-- Definitional unfolding of `carPrefSet`. -/
theorem carPrefSet_def {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    carPrefSet k ℓ π i =
      if (π i : ℕ) = 0 then ∅
      else Finset.univ.filter fun a : Fin n ↦ pullbackStep k ℓ (priorOccupied π i) a = some i :=
  rfl

@[simp, grind =]
theorem carPrefSet_of_eq_zero {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)} {i : Fin n}
    (h0 : π i = 0) : carPrefSet k ℓ π i = ∅ := by
  simp [carPrefSet_def, h0]

/-- Unfolding of `carPrefSet` at an occupied spot (`0 < π i`). -/
theorem carPrefSet_of_pos {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)} {i : Fin n}
    (hi : 0 < (π i : ℕ)) :
    carPrefSet k ℓ π i =
      Finset.univ.filter fun a : Fin n ↦ pullbackStep k ℓ (priorOccupied π i) a = some i := by
  have hne : (π i : ℕ) ≠ 0 := Nat.ne_of_gt hi
  simp [carPrefSet_def, hne]

@[simp, grind =]
theorem mem_carPrefSet {m n : ℕ} {k ℓ : ℕ} {π : Fin n → Fin (m + 1)} {i a : Fin n} :
    a ∈ carPrefSet k ℓ π i ↔
      0 < (π i : ℕ) ∧ pullbackStep k ℓ (priorOccupied π i) a = some i := by
  rw [carPrefSet_def]
  split_ifs with h0
  · simp [h0]
  · have hpos : 0 < (π i : ℕ) := Nat.pos_of_ne_zero h0
    simp [hpos]

/-- At any occupied spot `i` (`0 < π i`), spot `i` itself belongs to `carPrefSet k ℓ π i`. -/
theorem self_mem_carPrefSet {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)} {i : Fin n}
    (hi : 0 < (π i : ℕ)) : i ∈ carPrefSet k ℓ π i :=
  mem_carPrefSet.mpr ⟨hi, pullbackStep_eq_some_of_notMem k ℓ (self_notMem_priorOccupied π i)⟩

/-- Once `n - 1 ≤ ℓ`, `carPrefSet k ℓ π i` is independent of `ℓ`. -/
theorem carPrefSet_eq_of_ge_ell {m n : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : n - 1 ≤ ℓ₁)
    (h₂ : n - 1 ≤ ℓ₂) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    carPrefSet k ℓ₁ π i = carPrefSet k ℓ₂ π i := by
  ext a
  simp only [mem_carPrefSet, pullbackStep_eq_of_ge_ell k h₁ h₂]

/-- **Global fiber characterization of `carPrefSet`**: for a valid parking outcome `π`, if car `c`
parks at spot `i` (`π i = c.succ`), then `a ∈ carPrefSet k ℓ π i` if and only if some `(k, ℓ)`-
pullback parking function `α` with outcome `π` assigns preference `a` to car `c`. -/
theorem mem_carPrefSet_iff_exists_outcomeFiber {m n : ℕ} (k ℓ : ℕ)
    {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n) {i : Fin n} {c : Fin m}
    (hic : π i = c.succ) (a : Fin n) :
    a ∈ carPrefSet k ℓ π i ↔ ∃ α ∈ outcomeFiber m n k ℓ π, α c = a := by
  have hpo : IsParkingOutcome π := mem_parkingOutcomes.mp hπ
  constructor
  · intro ha
    have hstep : pullbackStep k ℓ (priorOccupied π i) a = some i := (mem_carPrefSet.mp ha).2
    let α : Fin m → Fin n := fun d ↦ if d = c then a else posOfOutcome π hpo d
    refine ⟨α, mem_outcomeFiber.mpr ?_, by simp [α]⟩
    refine pullbackOutcome_eq_some_iff.mpr ⟨hpo, fun j d hjd ↦ ?_⟩
    rw [← priorOccupied_def]
    by_cases hdc : d = c
    · subst hdc
      have hji : j = i := by
        have hj := (posOfOutcome_eq_iff hpo d j).mpr hjd
        have hi := (posOfOutcome_eq_iff hpo d i).mpr hic
        exact hj.symm.trans hi
      subst hji
      simpa [α] using hstep
    · have hpos_eq : posOfOutcome π hpo d = j := (posOfOutcome_eq_iff hpo d j).mpr hjd
      simp only [α, hdc, ↓reduceIte, hpos_eq]
      exact pullbackStep_eq_some_of_notMem k ℓ (self_notMem_priorOccupied π j)
  · rintro ⟨α, hα, rfl⟩
    have hout := pullbackOutcome_eq_some_iff.mp (mem_outcomeFiber.mp hα)
    refine mem_carPrefSet.mpr ⟨by simp [hic], ?_⟩
    rw [priorOccupied_def]
    exact hout.2 i c hic

/-- A preference tuple `α` lies in `outcomeFiber m n k ℓ π` for `π ∈ parkingOutcomes m n` if and
only if each car `c` chooses a preference in `carPrefSet k ℓ π (posOfOutcome π hpo c)`. -/
theorem mem_outcomeFiber_iff_forall_mem_carPrefSet {m n : ℕ} (k ℓ : ℕ)
    {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n) (α : Fin m → Fin n) :
    α ∈ outcomeFiber m n k ℓ π ↔
      ∀ c : Fin m, α c ∈ carPrefSet k ℓ π (posOfOutcome π (mem_parkingOutcomes.mp hπ) c) := by
  have hpo : IsParkingOutcome π := mem_parkingOutcomes.mp hπ
  rw [mem_outcomeFiber, pullbackOutcome_eq_some_iff]
  simp only [mem_carPrefSet, priorOccupied_def]
  constructor
  · rintro ⟨_, hall⟩ c
    have hc := apply_posOfOutcome hpo c
    exact ⟨by simp [hc], hall _ c hc⟩
  · intro hall
    refine ⟨hpo, fun i c hic ↦ ?_⟩
    have hi : posOfOutcome π hpo c = i := (posOfOutcome_eq_iff hpo c i).mpr hic
    exact hi ▸ (hall c).2

/-- Explicit bijection between the outcome fiber `outcomeFiber m n k ℓ π` of a valid outcome `π` and
the Cartesian product of single-car preference sets across all `m` cars. -/
def outcomeFiberEquivPiCarPrefSet {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)}
    (hπ : π ∈ parkingOutcomes m n) :
    {α // α ∈ outcomeFiber m n k ℓ π} ≃
      ((c : Fin m) →
        {a // a ∈ carPrefSet k ℓ π (posOfOutcome π (mem_parkingOutcomes.mp hπ) c)}) where
  toFun α c := ⟨α.1 c, (mem_outcomeFiber_iff_forall_mem_carPrefSet k ℓ hπ α.1).mp α.2 c⟩
  invFun f := ⟨fun c ↦ (f c).1,
    (mem_outcomeFiber_iff_forall_mem_carPrefSet k ℓ hπ _).mpr fun c ↦ (f c).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem coe_outcomeFiberEquivPiCarPrefSet_apply {m n : ℕ} (k ℓ : ℕ)
    {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n)
    (α : {α // α ∈ outcomeFiber m n k ℓ π}) (c : Fin m) :
    ((outcomeFiberEquivPiCarPrefSet k ℓ hπ α c :
      {a // a ∈ carPrefSet k ℓ π (posOfOutcome π (mem_parkingOutcomes.mp hπ) c)}) : Fin n) =
      α.1 c :=
  rfl

@[simp, grind =]
theorem coe_outcomeFiberEquivPiCarPrefSet_symm_apply {m n : ℕ} (k ℓ : ℕ)
    {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n)
    (f : (c : Fin m) →
      {a // a ∈ carPrefSet k ℓ π (posOfOutcome π (mem_parkingOutcomes.mp hπ) c)})
    (c : Fin m) :
    ((outcomeFiberEquivPiCarPrefSet k ℓ hπ).symm f : Fin m → Fin n) c = (f c).1 :=
  rfl

/-- Product of single-car preference counts over the `m` cars equals `|outcomeFiber m n k ℓ π|`. -/
theorem card_outcomeFiber_eq_prod_cars {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)}
    (hπ : π ∈ parkingOutcomes m n) :
    (outcomeFiber m n k ℓ π).card =
      ∏ c : Fin m, (carPrefSet k ℓ π (posOfOutcome π (mem_parkingOutcomes.mp hπ) c)).card := by
  have hcard := Fintype.card_congr (outcomeFiberEquivPiCarPrefSet k ℓ hπ)
  simp only [Fintype.card_coe, Fintype.card_pi] at hcard
  exact hcard

/-! ### Semantic backward/forward preference counts and contiguous run lengths -/

/-- Semantic backward preference count `\mathrm{B}(π_i)`: number of preferences `a > i` in
`carPrefSet k ℓ π i` from which car `π_i` found `a` occupied and backed into spot `i` (equal to `0`
when `π i = 0`). -/
def backPrefCount {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) : ℕ :=
  ((carPrefSet k ℓ π i).filter fun a ↦ i < a).card

/-- Definitional unfolding of `backPrefCount`. -/
theorem backPrefCount_def {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    backPrefCount k ℓ π i = ((carPrefSet k ℓ π i).filter fun a ↦ i < a).card :=
  rfl

/-- At a vacant spot (`π i = 0`), `backPrefCount` vanishes. -/
@[simp, grind =]
theorem backPrefCount_of_eq_zero {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)} {i : Fin n}
    (h0 : π i = 0) : backPrefCount k ℓ π i = 0 := by
  simp [backPrefCount_def, h0]

/-- Semantic forward preference count `\mathrm{F}(π_i)`: number of preferences `a < i` in
`carPrefSet k ℓ π i` from which car `π_i` found `[a - k, a]` occupied and pulled forward into spot
`i` (equal to `0` when `π i = 0`). -/
def fwdPrefCount {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) : ℕ :=
  ((carPrefSet k ℓ π i).filter fun a ↦ a < i).card

/-- Definitional unfolding of `fwdPrefCount`. -/
theorem fwdPrefCount_def {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    fwdPrefCount k ℓ π i = ((carPrefSet k ℓ π i).filter fun a ↦ a < i).card :=
  rfl

/-- At a vacant spot (`π i = 0`), `fwdPrefCount` vanishes. -/
@[simp, grind =]
theorem fwdPrefCount_of_eq_zero {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)} {i : Fin n}
    (h0 : π i = 0) : fwdPrefCount k ℓ π i = 0 := by
  simp [fwdPrefCount_def, h0]

/-- Once `n - 1 ≤ ℓ`, `fwdPrefCount k ℓ π i` is independent of `ℓ`. -/
theorem fwdPrefCount_eq_of_ge_ell {m n : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : n - 1 ≤ ℓ₁)
    (h₂ : n - 1 ≤ ℓ₂) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    fwdPrefCount k ℓ₁ π i = fwdPrefCount k ℓ₂ π i := by
  simp only [fwdPrefCount_def, carPrefSet_eq_of_ge_ell k h₁ h₂]

/-- Length `\mathrm{Right}(π_i)` of the longest contiguous subsequence `π_{i+1}, …, π_{i+x}` to the
immediate right of spot `i` consisting of strictly earlier cars (`0 < π t < π i`); equal to `0` when
`π i = 0`. -/
def lookRight {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) : ℕ :=
  let valid := (Finset.range (n - (i : ℕ))).filter fun x ↦
    ∀ t : Fin n, (i : ℕ) < (t : ℕ) → (t : ℕ) ≤ (i : ℕ) + x → 0 < (π t : ℕ) ∧ π t < π i
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.sub_pos_of_lt i.2), fun _ hgt hle ↦ by omega⟩⟩
  valid.max' hne

/-- Definitional unfolding of `lookRight`. -/
theorem lookRight_def {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) :
    lookRight π i =
      let valid := (Finset.range (n - (i : ℕ))).filter fun x ↦
        ∀ t : Fin n, (i : ℕ) < (t : ℕ) → (t : ℕ) ≤ (i : ℕ) + x → 0 < (π t : ℕ) ∧ π t < π i
      valid.max' ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.sub_pos_of_lt i.2), fun _ hgt hle ↦ by omega⟩⟩ :=
  rfl

/-- Characterization of `x ≤ lookRight π i`: `x` spots lie strictly to the right of `i` within
`Fin n` and all of them belong to `priorOccupied π i`. -/
theorem le_lookRight_iff {m n : ℕ} {π : Fin n → Fin (m + 1)} {i : Fin n} {x : ℕ} :
    x ≤ lookRight π i ↔
      (i : ℕ) + x < n ∧
        ∀ t : Fin n, (i : ℕ) < (t : ℕ) → (t : ℕ) ≤ (i : ℕ) + x → t ∈ priorOccupied π i := by
  rw [lookRight_def]
  let valid := (Finset.range (n - (i : ℕ))).filter fun y ↦
    ∀ t : Fin n, (i : ℕ) < (t : ℕ) → (t : ℕ) ≤ (i : ℕ) + y → 0 < (π t : ℕ) ∧ π t < π i
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.sub_pos_of_lt i.2), fun _ hgt hle ↦ by omega⟩⟩
  change x ≤ valid.max' hne ↔ _
  have hmax := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hlt_max : (i : ℕ) + valid.max' hne < n := by
    have hr := Finset.mem_range.mp hmax.1; omega
  simp only [mem_priorOccupied]
  constructor
  · intro hx
    exact ⟨by omega, fun t hgt hle ↦ hmax.2 t hgt (by omega)⟩
  · rintro ⟨hlt, hall⟩
    exact Finset.le_max' valid x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)

/-- The contiguous right run from spot `i` stays inside `Fin n`. -/
theorem lookRight_add_lt {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) :
    (i : ℕ) + lookRight π i < n :=
  (le_lookRight_iff.mp le_rfl).1

@[simp, grind =]
theorem lookRight_of_eq_zero {m n : ℕ} {π : Fin n → Fin (m + 1)} {i : Fin n} (h0 : π i = 0) :
    lookRight π i = 0 := by
  by_contra hne
  have h1 : 1 ≤ lookRight π i := Nat.pos_of_ne_zero hne
  obtain ⟨hlt, hall⟩ := le_lookRight_iff.mp h1
  have ht := hall ⟨(i : ℕ) + 1, hlt⟩ (by simp) (by simp)
  simp [h0] at ht

/-- Length `\mathrm{Left}(π_i)` of the longest contiguous subsequence `π_{i-x}, …, π_{i-1}` to the
immediate left of spot `i` consisting of strictly earlier cars (`0 < π t < π i`); equal to `0` when
`π i = 0`. -/
def lookLeft {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) : ℕ :=
  let valid := (Finset.range ((i : ℕ) + 1)).filter fun x ↦
    ∀ t : Fin n, (i : ℕ) - x ≤ (t : ℕ) → (t : ℕ) < (i : ℕ) → 0 < (π t : ℕ) ∧ π t < π i
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), fun _ hge hlt ↦ by omega⟩⟩
  valid.max' hne

/-- Definitional unfolding of `lookLeft`. -/
theorem lookLeft_def {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) :
    lookLeft π i =
      let valid := (Finset.range ((i : ℕ) + 1)).filter fun x ↦
        ∀ t : Fin n, (i : ℕ) - x ≤ (t : ℕ) → (t : ℕ) < (i : ℕ) → 0 < (π t : ℕ) ∧ π t < π i
      valid.max' ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos _), fun _ hge hlt ↦ by omega⟩⟩ :=
  rfl

/-- Characterization of `x ≤ lookLeft π i`: `x ≤ i` and all `x` spots immediately to the left of `i`
belong to `priorOccupied π i`. -/
theorem le_lookLeft_iff {m n : ℕ} {π : Fin n → Fin (m + 1)} {i : Fin n} {x : ℕ} :
    x ≤ lookLeft π i ↔
      x ≤ (i : ℕ) ∧
        ∀ t : Fin n, (i : ℕ) - x ≤ (t : ℕ) → (t : ℕ) < (i : ℕ) → t ∈ priorOccupied π i := by
  rw [lookLeft_def]
  let valid := (Finset.range ((i : ℕ) + 1)).filter fun y ↦
    ∀ t : Fin n, (i : ℕ) - y ≤ (t : ℕ) → (t : ℕ) < (i : ℕ) → 0 < (π t : ℕ) ∧ π t < π i
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), fun _ hge hlt ↦ by omega⟩⟩
  change x ≤ valid.max' hne ↔ _
  have hmax := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hle_max : valid.max' hne ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmax.1)
  simp only [mem_priorOccupied]
  constructor
  · intro hx
    exact ⟨by omega, fun t hge hlt ↦ hmax.2 t (by omega) hlt⟩
  · rintro ⟨hle, hall⟩
    exact Finset.le_max' valid x
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hall⟩)

/-- The contiguous left run from spot `i` has length at most `i`. -/
theorem lookLeft_le {m n : ℕ} (π : Fin n → Fin (m + 1)) (i : Fin n) :
    lookLeft π i ≤ (i : ℕ) :=
  (le_lookLeft_iff.mp le_rfl).1

@[simp, grind =]
theorem lookLeft_of_eq_zero {m n : ℕ} {π : Fin n → Fin (m + 1)} {i : Fin n} (h0 : π i = 0) :
    lookLeft π i = 0 := by
  by_contra hne
  have h1 : 1 ≤ lookLeft π i := Nat.pos_of_ne_zero hne
  obtain ⟨hle, hall⟩ := le_lookLeft_iff.mp h1
  have ht := hall ⟨(i : ℕ) - 1, by omega⟩ (by simp) (by simp; omega)
  simp [h0] at ht

private lemma notMem_priorOccupied_before_lookLeft {m n : ℕ} {π : Fin n → Fin (m + 1)}
    {i : Fin n} (h : lookLeft π i < (i : ℕ)) :
    (⟨(i : ℕ) - lookLeft π i - 1, by omega⟩ : Fin n) ∉ priorOccupied π i := by
  intro hmem
  have hle : lookLeft π i + 1 ≤ lookLeft π i := by
    refine le_lookLeft_iff.mpr ⟨by omega, fun t hge hlt ↦ ?_⟩
    rcases eq_or_lt_of_le hge with heq | hgt
    · have htb : t = ⟨(i : ℕ) - lookLeft π i - 1, by omega⟩ := Fin.ext (by simp only; omega)
      exact htb ▸ hmem
    · exact (le_lookLeft_iff.mp le_rfl).2 t (by omega) hlt
  omega

private lemma card_filter_Ioc_fin {n : ℕ} (i : Fin n) (r : ℕ) (hr : (i : ℕ) + r < n) :
    (Finset.univ.filter fun a : Fin n ↦ (i : ℕ) < (a : ℕ) ∧ (a : ℕ) ≤ (i : ℕ) + r).card = r := by
  refine Eq.trans ?_ (Finset.card_range r)
  refine Finset.card_bij (fun a _ ↦ (a : ℕ) - ((i : ℕ) + 1))
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_range.mpr (by omega))
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact Fin.ext (by omega))
    (fun u hu ↦ by
      have hult := Finset.mem_range.mp hu
      exact ⟨⟨(i : ℕ) + 1 + u, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega, by simp only; omega⟩,
        by simp only; omega⟩)

private lemma card_filter_Ico_fin {n : ℕ} (lo : ℕ) (i : Fin n) (hlo : lo ≤ (i : ℕ)) :
    (Finset.univ.filter fun a : Fin n ↦ lo ≤ (a : ℕ) ∧ (a : ℕ) < (i : ℕ)).card =
      (i : ℕ) - lo := by
  refine Eq.trans ?_ (Finset.card_range ((i : ℕ) - lo))
  refine Finset.card_bij (fun a _ ↦ (a : ℕ) - lo)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_range.mpr (by omega))
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact Fin.ext (by omega))
    (fun u hu ↦ by
      have hult := Finset.mem_range.mp hu
      exact ⟨⟨lo + u, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega, by simp only; omega⟩,
        by simp only; omega⟩)

/-- **Backward preference count formula**: for every outcome vector `π` and spot `i`, the number of
backward preferences `\mathrm{B}(π_i)` equals `min (lookRight π i) k`. -/
theorem backPrefCount_eq_min {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    backPrefCount k ℓ π i = min (lookRight π i) k := by
  rcases Nat.eq_zero_or_pos (π i : ℕ) with h0 | hpos
  · have hπ0 : π i = 0 := Fin.ext h0
    simp [hπ0]
  · rw [backPrefCount_def]
    let r := min (lookRight π i) k
    have hlt_r : (i : ℕ) + r < n := by
      have h := lookRight_add_lt π i; omega
    have hset : ((carPrefSet k ℓ π i).filter fun a ↦ i < a) =
        Finset.univ.filter fun a : Fin n ↦ (i : ℕ) < (a : ℕ) ∧ (a : ℕ) ≤ (i : ℕ) + r := by
      ext a
      simp only [Finset.mem_filter, mem_carPrefSet, Finset.mem_univ, true_and, hpos]
      constructor
      · rintro ⟨hstep, hia⟩
        obtain ⟨_, hge, hall⟩ := (pullbackStep_eq_some_iff_back (le_of_lt hia)).mp hstep
        have hlr : (a : ℕ) - (i : ℕ) ≤ lookRight π i :=
          le_lookRight_iff.mpr ⟨by omega, fun t hgt hle ↦ hall t hgt (Fin.le_def.mpr (by omega))⟩
        exact ⟨hia, by omega⟩
      · rintro ⟨hia, hle⟩
        have hia' : i < a := hia
        refine ⟨(pullbackStep_eq_some_iff_back (le_of_lt hia')).mpr
          ⟨self_notMem_priorOccupied π i, by omega, fun t hgt hta ↦ ?_⟩, hia'⟩
        have hlr : r ≤ lookRight π i := min_le_left _ _
        exact (le_lookRight_iff.mp hlr).2 t hgt (le_trans hta hle)
    rw [hset, card_filter_Ioc_fin i r hlt_r]

/-- `backPrefCount` does not depend on the forward tolerance `ℓ`. -/
theorem backPrefCount_indep_ell {m n : ℕ} (k ℓ₁ ℓ₂ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    backPrefCount k ℓ₁ π i = backPrefCount k ℓ₂ π i := by
  rw [backPrefCount_eq_min, backPrefCount_eq_min]

private lemma mem_carPrefSet_lt_iff {m n k ℓ : ℕ} {π : Fin n → Fin (m + 1)} {i a : Fin n}
    (hpos : 0 < (π i : ℕ)) (hai : a < i) :
    a ∈ carPrefSet k ℓ π i ↔
      (i : ℕ) ≤ (a : ℕ) + ℓ ∧
        ∀ t : Fin n, (a : ℕ) - k ≤ (t : ℕ) → t < i → t ∈ priorOccupied π i := by
  rw [mem_carPrefSet, pullbackStep_eq_some_iff_fwd hai]
  simp only [hpos, self_notMem_priorOccupied, not_false_eq_true, true_and]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hb, hf⟩ t htge hti ↦ ?_, fun hall ↦ ⟨?_, ?_⟩⟩
  · rcases le_or_gt t a with hta | hat
    · exact hb t htge hta
    · exact hf t hat hti
  · exact fun t htge hta ↦ hall t htge (lt_of_le_of_lt hta hai)
  · exact fun t hat hti ↦ hall t (by omega) hti

/-- **Forward preference count formula (in `ℕ`)**: closed-form expression for `\mathrm{F}(π_i)` in
terms of `lookLeft π i`, `k`, and `ℓ`. -/
theorem fwdPrefCount_eq_nat {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    fwdPrefCount k ℓ π i =
      if (π i : ℕ) = 0 then 0
      else if lookLeft π i = 0 then 0
      else if lookLeft π i = (i : ℕ) then min (i : ℕ) ℓ
      else min (lookLeft π i - k) ℓ := by
  rcases Nat.eq_zero_or_pos (π i : ℕ) with h0 | hpos
  · have hπ0 : π i = 0 := Fin.ext h0
    simp [hπ0]
  · have hne0 : (π i : ℕ) ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne0, ↓reduceIte, fwdPrefCount_def]
    have hL_le : lookLeft π i ≤ (i : ℕ) := lookLeft_le π i
    split_ifs with hL0 hLi
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨ha_pref, hai⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hall⟩ := (mem_carPrefSet_lt_iff hpos hai).mp ha_pref
      have hlt : lookLeft π i < (i : ℕ) := by
        have hai' : (a : ℕ) < (i : ℕ) := hai; omega
      have hb_not := notMem_priorOccupied_before_lookLeft hlt
      exact hb_not (hall ⟨(i : ℕ) - lookLeft π i - 1, by omega⟩
        (by dsimp; have hai' : (a : ℕ) < (i : ℕ) := hai; omega)
        (Fin.lt_def.mpr (by dsimp; omega)))
    · have hset : ((carPrefSet k ℓ π i).filter fun a ↦ a < i) =
          Finset.univ.filter fun a : Fin n ↦ (i : ℕ) - ℓ ≤ (a : ℕ) ∧ (a : ℕ) < (i : ℕ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ha_pref, hai⟩
          have hle := ((mem_carPrefSet_lt_iff hpos hai).mp ha_pref).1
          exact ⟨by omega, hai⟩
        · rintro ⟨hge, hai⟩
          have hai' : a < i := hai
          refine ⟨(mem_carPrefSet_lt_iff hpos hai').mpr ⟨by omega, fun t _ hti ↦ ?_⟩, hai'⟩
          have hfull := (le_lookLeft_iff.mp (le_of_eq hLi.symm)).2
          exact hfull t (by omega) hti
      rw [hset, card_filter_Ico_fin ((i : ℕ) - ℓ) i (Nat.sub_le _ _)]
      omega
    · have hlt : lookLeft π i < (i : ℕ) := lt_of_le_of_ne hL_le hLi
      let lo := min (max ((i : ℕ) - lookLeft π i + k) ((i : ℕ) - ℓ)) (i : ℕ)
      have hset : ((carPrefSet k ℓ π i).filter fun a ↦ a < i) =
          Finset.univ.filter fun a : Fin n ↦ lo ≤ (a : ℕ) ∧ (a : ℕ) < (i : ℕ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ha_pref, hai⟩
          obtain ⟨hle, hall⟩ := (mem_carPrefSet_lt_iff hpos hai).mp ha_pref
          have hak : (i : ℕ) - lookLeft π i + k ≤ (a : ℕ) := by
            by_contra hnot
            have hb_not := notMem_priorOccupied_before_lookLeft hlt
            exact hb_not (hall ⟨(i : ℕ) - lookLeft π i - 1, by omega⟩
              (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega)))
          exact ⟨by dsimp [lo]; omega, hai⟩
        · rintro ⟨hge, hai⟩
          have hai' : a < i := hai
          have hge' : max ((i : ℕ) - lookLeft π i + k) ((i : ℕ) - ℓ) ≤ (a : ℕ) := by
            dsimp [lo] at hge; omega
          refine ⟨(mem_carPrefSet_lt_iff hpos hai').mpr ⟨by omega, fun t htge hti ↦ ?_⟩, hai'⟩
          exact (le_lookLeft_iff.mp le_rfl).2 t (by omega) hti
      rw [hset, card_filter_Ico_fin lo i (min_le_right _ _)]
      dsimp [lo]
      omega

/-- **Forward preference count formula (in `ℤ`)**: exact piecewise expression for `\mathrm{F}(π_i)`
matching `\max(\min(\mathrm{Left}(π_i) - k, ℓ), 0)` on the interior branch
`0 < lookLeft π i < i`. -/
theorem fwdPrefCount_eq {m n : ℕ} (k ℓ : ℕ) (π : Fin n → Fin (m + 1)) (i : Fin n) :
    (fwdPrefCount k ℓ π i : ℤ) =
      if (π i : ℕ) = 0 then 0
      else if lookLeft π i = 0 then 0
      else if lookLeft π i = (i : ℕ) then min (i : ℤ) (ℓ : ℤ)
      else max (min ((lookLeft π i : ℤ) - (k : ℤ)) (ℓ : ℤ)) 0 := by
  rw [fwdPrefCount_eq_nat]
  split_ifs <;> omega

/-- **Single-car preference count**: at every occupied spot `i` (`0 < π i`),
`|carPrefSet k ℓ π i| = backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1`. -/
theorem card_carPrefSet {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)} {i : Fin n}
    (hi : 0 < (π i : ℕ)) :
    (carPrefSet k ℓ π i).card = backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1 := by
  let B := (carPrefSet k ℓ π i).filter fun a ↦ i < a
  let F := (carPrefSet k ℓ π i).filter fun a ↦ a < i
  have hpart : carPrefSet k ℓ π i = (B ∪ F) ∪ {i} := by
    ext a
    simp only [B, F, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ha
      rcases lt_trichotomy i a with hgt | rfl | hlt
      · exact Or.inl (Or.inl ⟨ha, hgt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨ha, hlt⟩)
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | rfl)
      · exact ha
      · exact ha
      · exact self_mem_carPrefSet k ℓ hi
  have hdisjBF : Disjoint B F := Finset.disjoint_left.mpr fun a haB haF ↦
    lt_asymm (Finset.mem_filter.mp haB).2 (Finset.mem_filter.mp haF).2
  have hdisjI : Disjoint (B ∪ F) {i} := Finset.disjoint_singleton_right.mpr fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with haB | haF
    · exact lt_irrefl i (Finset.mem_filter.mp haB).2
    · exact lt_irrefl i (Finset.mem_filter.mp haF).2
  rw [hpart, Finset.card_union_of_disjoint hdisjI, Finset.card_union_of_disjoint hdisjBF,
    Finset.card_singleton, backPrefCount_def, fwdPrefCount_def]

/-! ### Outcome-fiber product formula and counting through outcomes -/

/-- **Outcome fiber cardinality**: for any valid parking outcome `π ∈ parkingOutcomes m n`, the
number of `(k, ℓ)`-pullback `(m, n)`-parking functions with outcome `π` is
`∏ i : Fin n, (backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1)`. -/
theorem card_outcomeFiber {m n : ℕ} (k ℓ : ℕ) {π : Fin n → Fin (m + 1)}
    (hπ : π ∈ parkingOutcomes m n) :
    (outcomeFiber m n k ℓ π).card =
      ∏ i : Fin n, (backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1) := by
  have hpo : IsParkingOutcome π := mem_parkingOutcomes.mp hπ
  rw [card_outcomeFiber_eq_prod_cars k ℓ hπ]
  have heq_cars :
      ∏ c : Fin m, (carPrefSet k ℓ π (posOfOutcome π hpo c)).card =
        ∏ c : Fin m,
          (backPrefCount k ℓ π (posOfOutcome π hpo c) +
            fwdPrefCount k ℓ π (posOfOutcome π hpo c) + 1) := by
    refine Finset.prod_congr rfl fun c _ ↦ card_carPrefSet k ℓ ?_
    rw [apply_posOfOutcome hpo c]
    exact Nat.succ_pos _
  rw [heq_cars, ← Finset.prod_image (f := fun i ↦ backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1)
    (fun c₁ _ c₂ _ h ↦ (posOfOutcome π hpo).injective h)]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
  rcases Fin.eq_zero_or_eq_succ (π i) with h0 | ⟨c, hc⟩
  · simp [h0]
  · exfalso
    exact hnot (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, (posOfOutcome_eq_iff hpo c i).mpr hc⟩)

/-- Partition identity summing `|outcomeFiber m n k ℓ π|` over all valid parking outcomes `π`. -/
theorem card_pullbackPF_eq_sum_outcomeFiber (m n k ℓ : ℕ) :
    (pullbackPF m n k ℓ).card =
      ∑ π ∈ parkingOutcomes m n, (outcomeFiber m n k ℓ π).card := by
  rw [← biUnion_outcomeFiber m n k ℓ, Finset.card_biUnion]
  intro π₁ _ π₂ _ hne
  exact pairwiseDisjoint_outcomeFiber m n k ℓ (Set.mem_univ π₁) (Set.mem_univ π₂) hne

/-- **Counting `(k, ℓ)`-pullback `(m, n)`-parking functions through outcomes**:
`|PF_{m,n}(k, ℓ)| = ∑_{π ∈ mathfrak{S}_{m,n}} ∏_{i=1}^n (B(π_i) + F(π_i) + 1)`. -/
theorem card_pullbackPF_eq_sum_outcomes (m n k ℓ : ℕ) :
    (pullbackPF m n k ℓ).card =
      ∑ π ∈ parkingOutcomes m n,
        ∏ i : Fin n, (backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1) := by
  rw [card_pullbackPF_eq_sum_outcomeFiber]
  exact Finset.sum_congr rfl fun π hπ ↦ card_outcomeFiber k ℓ hπ

/-- Counting `k`-Naples `(m, n)`-parking functions through outcomes using any forward bound
`ℓ ≥ n - 1` (including both `ℓ = n - 1` and `ℓ = n + 1`). -/
theorem card_kNaplesPF_eq_sum_outcomes_of_ge_ell {m n k ℓ : ℕ} (hℓ : n - 1 ≤ ℓ) :
    (kNaplesPF m n k).card =
      ∑ π ∈ parkingOutcomes m n,
        ∏ i : Fin n, (backPrefCount k ℓ π i + fwdPrefCount k ℓ π i + 1) := by
  rw [kNaplesPF_eq_pullbackPF, card_pullbackPF_eq_sum_outcomes]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [backPrefCount_indep_ell k (n - 1) ℓ, fwdPrefCount_eq_of_ge_ell k le_rfl hℓ]

/-- **Counting `k`-Naples `(m, n)`-parking functions through outcomes**: specializing `ℓ = n - 1`
gives `|PF_{m,n}(k)|`. Evaluating `backPrefCount` and `fwdPrefCount` at any `ℓ ≥ n - 1` yields the
same value by `card_kNaplesPF_eq_sum_outcomes_of_ge_ell`. -/
theorem card_kNaplesPF_eq_sum_outcomes (m n k : ℕ) :
    (kNaplesPF m n k).card =
      ∑ π ∈ parkingOutcomes m n,
        ∏ i : Fin n, (backPrefCount k (n - 1) π i + fwdPrefCount k (n - 1) π i + 1) :=
  card_kNaplesPF_eq_sum_outcomes_of_ge_ell le_rfl

/-- **Counting vacillating `(m, n)`-parking functions through outcomes**: specializing `k = ℓ = 1`
gives `|VPF_{m,n}|`. -/
theorem card_vacillatingPF_eq_sum_outcomes (m n : ℕ) :
    (vacillatingPF m n).card =
      ∑ π ∈ parkingOutcomes m n,
        ∏ i : Fin n, (backPrefCount 1 1 π i + fwdPrefCount 1 1 π i + 1) := by
  rw [vacillatingPF_def, card_pullbackPF_eq_sum_outcomes]

/-! ### Concrete `(8, 11)` benchmark example -/

/-- Benchmark outcome vector `π = 08134005672` for `m = 8` cars and `n = 11` spots. -/
def examplePi27 : Fin 11 → Fin (8 + 1) :=
  ![0, 8, 1, 3, 4, 0, 0, 5, 6, 7, 2]

/-- `examplePi27` is a valid `(8, 11)`-parking outcome. -/
theorem isParkingOutcome_examplePi27 : IsParkingOutcome examplePi27 := by
  decide

/-- `examplePi27` belongs to `parkingOutcomes 8 11`. -/
theorem mem_parkingOutcomes_examplePi27 : examplePi27 ∈ parkingOutcomes 8 11 :=
  (mem_parkingOutcomes (m := 8) (n := 11) (π := examplePi27)).mpr isParkingOutcome_examplePi27

/-- Under `k = 1` and `ℓ = 2`, the single-car preference sets for cars `1, …, 8` in `examplePi27`
have cardinalities `[1, 1, 1, 2, 1, 1, 3, 2]`. -/
theorem card_carPrefSet_examplePi27 :
    (fun c : Fin 8 ↦
      (carPrefSet 1 2 examplePi27
        (posOfOutcome examplePi27 isParkingOutcome_examplePi27 c)).card) =
      ![1, 1, 1, 2, 1, 1, 3, 2] := by
  have hpos : ∀ c : Fin 8,
      posOfOutcome examplePi27 isParkingOutcome_examplePi27 c =
        (![2, 10, 3, 4, 7, 8, 9, 1] : Fin 8 → Fin 11) c := by
    intro c
    rw [posOfOutcome_eq_iff]
    revert c
    decide
  funext c
  rw [hpos c]
  revert c
  decide

/-- Under `k = 1` and `ℓ = 2`, exactly `12` pullback `(8, 11)`-parking functions produce the
outcome `examplePi27`. -/
theorem card_outcomeFiber_examplePi27 :
    (outcomeFiber 8 11 1 2 examplePi27).card = 12 := by
  rw [card_outcomeFiber 1 2 mem_parkingOutcomes_examplePi27]
  decide

end Papers.arxiv_2503_17256
