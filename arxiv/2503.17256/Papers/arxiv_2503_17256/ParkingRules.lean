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

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Papers.arxiv_2503_17256.Outcomes

/-!
# Classical, `k`-Naples, `ℓ`-Interval, Vacillating, and Heterogeneous Parking Rules

This module formalizes the classical `(m, n)`-parking rule, `k`-Naples `(m, n)`-parking rule,
`ℓ`-interval `(m, n)`-parking rule, vacillating `(m, n)`-parking rule, and car-specific
heterogeneous `(k_i, ℓ_i)`-pullback parking rule from `arXiv:2503.17256v1` under standard Lean
axioms, proving their parameter-specialization identities with `pullbackPF`, the equivalence of
`classicalPF n n` with the canonical `Combinatorics.parkingFunctions n` carrier, and the concrete
examples from Section 1.

## Main declarations

* `Papers.arxiv_2503_17256.classicalStep`, `Papers.arxiv_2503_17256.IsClassicalPF`,
  `Papers.arxiv_2503_17256.classicalPF`,
  `Papers.arxiv_2503_17256.isClassicalPF_self_iff_isParkingFunction`,
  `Papers.arxiv_2503_17256.classicalPF_self_eq_parkingFunctions`: classical `(m, n)`-parking
  functions and equivalence on `m = n` with `Combinatorics.IsParkingFunction`.
* `Papers.arxiv_2503_17256.naplesStep`, `Papers.arxiv_2503_17256.IsKNaplesPF`,
  `Papers.arxiv_2503_17256.kNaplesPF`, `Papers.arxiv_2503_17256.kNaplesPFSelf`,
  `Papers.arxiv_2503_17256.kNaplesPF_eq_pullbackPF`: `k`-Naples `(m, n)`-parking functions and
  specialization `PF_{m,n}(k) = PF_{m,n}(k, n - 1)`.
* `Papers.arxiv_2503_17256.IsIntervalPF`, `Papers.arxiv_2503_17256.intervalPF`,
  `Papers.arxiv_2503_17256.intervalPF_sub_one`,
  `Papers.arxiv_2503_17256.IsVacillatingPF`, `Papers.arxiv_2503_17256.vacillatingPF`,
  `Papers.arxiv_2503_17256.vacillatingPFSelf`,
  `Papers.arxiv_2503_17256.IsHeterogeneousPullbackPF`: `ℓ`-interval, vacillating, and
  heterogeneous `(k_i, ℓ_i)`-pullback parking functions.
* `Papers.arxiv_2503_17256.mem_classicalPF_example`,
  `Papers.arxiv_2503_17256.notMem_classicalPF_example`,
  `Papers.arxiv_2503_17256.notMem_intervalPF_example`,
  `Papers.arxiv_2503_17256.mem_pullbackPF_example`,
  `Papers.arxiv_2503_17256.pullbackOutcome_example`,
  `Papers.arxiv_2503_17256.notMem_pullbackPF_example`: concrete benchmark examples.

## Source correspondence

* `arXiv:2503.17256v1`, Section 1 (pp. 2–4): classical, `k`-Naples, `ℓ`-interval, and `(k, ℓ)`-
  pullback parking rules and concrete examples including Figure 2.
* `arXiv:2503.17256v1`, Section 2.1 and Section 3.2: specializations `PF_{m,n}(k) =
  PF_{m,n}(k, n - 1)` and `VPF_{m,n} = PF_{m,n}(1, 1)`.
* `arXiv:2503.17256v1`, Section 4, item 1: car-specific `(k_i, ℓ_i)`-
  pullback rule.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Classical, `k`-Naples, `ℓ`-interval, vacillating, and heterogeneous specializations -/

/-- Sequential parking positions for the first `t ≤ m` cars under a car-indexed single-car step
rule `step`. -/
def stepPrefix {m n : ℕ} (step : Fin m → Finset (Fin n) → Fin n → Option (Fin n))
    (α : Fin m → Fin n) : (t : ℕ) → t ≤ m → Option (Fin t → Fin n)
  | 0, _ => some Fin.elim0
  | t + 1, ht =>
    match stepPrefix step α t (Nat.le_of_succ_le ht) with
    | none => none
    | some prev =>
      match step ⟨t, ht⟩ (Finset.univ.image prev) (α ⟨t, ht⟩) with
      | none => none
      | some s => some (Fin.snoc prev s)

private theorem stepPrefix_eq_pullbackPrefix {m n k ℓ : ℕ}
    {step : Fin m → Finset (Fin n) → Fin n → Option (Fin n)}
    (hstep : ∀ c occ a, step c occ a = pullbackStep k ℓ occ a) (α : Fin m → Fin n)
    (t : ℕ) (ht : t ≤ m) :
    stepPrefix step α t ht = pullbackPrefix k ℓ α t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [stepPrefix]
    rw [pullbackPrefix_succ, ih (Nat.le_of_succ_le ht)]
    cases pullbackPrefix k ℓ α t (Nat.le_of_succ_le ht) with
    | none => rfl
    | some prev =>
      dsimp only; rw [hstep]
      cases pullbackStep k ℓ (Finset.univ.image prev) (α ⟨t, ht⟩) <;> rfl

/-- Single-car classical parking step on `n` spots: parks at the smallest unoccupied spot `s ≥ a`,
or returns `none` if all spots from `a` to the end of the street are occupied. -/
def classicalStep {n : ℕ} (occ : Finset (Fin n)) (a : Fin n) : Option (Fin n) :=
  let avail := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a ≤ s
  if h : avail.Nonempty then some (avail.min' h) else none

/-- Definitional unfolding of `classicalStep`. -/
theorem classicalStep_def {n : ℕ} (occ : Finset (Fin n)) (a : Fin n) :
    classicalStep occ a =
      let avail := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a ≤ s
      if h : avail.Nonempty then some (avail.min' h) else none := rfl

/-- Whenever `n - 1 ≤ ℓ`, `classicalStep` agrees with `pullbackStep 0 ℓ`. -/
theorem classicalStep_eq_pullbackStep_of_ge {n ℓ : ℕ} (hℓ : n - 1 ≤ ℓ) (occ : Finset (Fin n))
    (a : Fin n) : classicalStep occ a = pullbackStep 0 ℓ occ a := by
  by_cases ha : a ∈ occ
  · rw [classicalStep_def, pullbackStep_def]
    let back := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - 0 ≤ (s : ℕ) ∧ s ≤ a
    have hb : ¬ back.Nonempty := by
      rintro ⟨s, hs⟩
      obtain ⟨hsnot, hsge, hsle⟩ := (Finset.mem_filter.mp hs).2
      have hsa : s = a := Fin.ext (by omega)
      exact hsnot (hsa ▸ ha)
    have hfwd :
        (Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s ∧ (s : ℕ) ≤ (a : ℕ) + ℓ) =
          Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a ≤ s := by
      ext s
      have hsle : (s : ℕ) ≤ (a : ℕ) + ℓ := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsle, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun h ↦ h1 (h ▸ ha)⟩⟩
    change _ = (if hb' : back.Nonempty then some (back.max' hb') else _)
    simp only [hb, ↓reduceDIte, hfwd]
  · rw [pullbackStep_eq_some_of_notMem 0 ℓ ha, classicalStep_def]
    let avail := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a ≤ s
    have hmem : a ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, le_rfl⟩
    have hav : avail.Nonempty := ⟨a, hmem⟩
    change (if h : avail.Nonempty then some (avail.min' h) else none) = some a
    simp only [hav, ↓reduceDIte, Option.some.injEq]
    exact le_antisymm (Finset.min'_le avail a hmem)
      (Finset.le_min' avail hav a fun s hs ↦ (Finset.mem_filter.mp hs).2.2)

@[simp, grind =]
theorem classicalStep_eq_pullbackStep {n : ℕ} (occ : Finset (Fin n)) (a : Fin n) :
    classicalStep occ a = pullbackStep 0 (n - 1) occ a :=
  classicalStep_eq_pullbackStep_of_ge le_rfl occ a

/-- Final parking positions of all `m` cars under the classical parking rule. -/
def classicalPositions {m n : ℕ} (α : Fin m → Fin n) : Option (Fin m → Fin n) :=
  stepPrefix (fun _ ↦ classicalStep) α m le_rfl

@[simp, grind =]
theorem classicalPositions_eq_pullbackPositions {m n : ℕ} (α : Fin m → Fin n) :
    classicalPositions α = pullbackPositions 0 (n - 1) α :=
  stepPrefix_eq_pullbackPrefix (fun _ ↦ classicalStep_eq_pullbackStep) α m le_rfl

/-- A preference tuple `α : Fin m → Fin n` is a classical `(m, n)`-parking function if all `m` cars
park successfully under the classical parking rule. -/
def IsClassicalPF {m n : ℕ} (α : Fin m → Fin n) : Prop :=
  (classicalPositions α).isSome

/-- Definitional unfolding of `IsClassicalPF`. -/
theorem isClassicalPF_def {m n : ℕ} (α : Fin m → Fin n) :
    IsClassicalPF α = ((classicalPositions α).isSome = true) := rfl

/-- Equivalence of `IsClassicalPF` with `IsPullbackPF 0 ℓ` whenever `n - 1 ≤ ℓ`. -/
theorem isClassicalPF_iff_isPullbackPF_of_ge {m n ℓ : ℕ} (hℓ : n - 1 ≤ ℓ) (α : Fin m → Fin n) :
    IsClassicalPF α ↔ IsPullbackPF 0 ℓ α := by
  simp only [isClassicalPF_def, isPullbackPF_def, classicalPositions, pullbackPositions_def,
    stepPrefix_eq_pullbackPrefix (fun _ ↦ classicalStep_eq_pullbackStep_of_ge hℓ)]

@[simp, grind =]
theorem isClassicalPF_iff_isPullbackPF {m n : ℕ} (α : Fin m → Fin n) :
    IsClassicalPF α ↔ IsPullbackPF 0 (n - 1) α :=
  isClassicalPF_iff_isPullbackPF_of_ge le_rfl α

/-- Decidability instance for `IsClassicalPF`. -/
instance instDecidableIsClassicalPF {m n : ℕ} (α : Fin m → Fin n) :
    Decidable (IsClassicalPF α) :=
  inferInstanceAs (Decidable ((classicalPositions α).isSome = true))

/-- The finset `PF_{m,n}` of classical `(m, n)`-parking functions. -/
def classicalPF (m n : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter IsClassicalPF

/-- Definitional unfolding of `classicalPF`. -/
theorem classicalPF_def (m n : ℕ) :
    classicalPF m n = Finset.univ.filter IsClassicalPF := rfl

@[simp, grind =]
theorem mem_classicalPF {m n : ℕ} {α : Fin m → Fin n} :
    α ∈ classicalPF m n ↔ IsClassicalPF α := by simp [classicalPF_def]

/-- The classical `(m, n)`-parking functions coincide with `(0, n - 1)`-pullback `(m, n)`-parking
functions. -/
theorem classicalPF_eq_pullbackPF (m n : ℕ) :
    classicalPF m n = pullbackPF m n 0 (n - 1) := by
  ext α; simp only [mem_classicalPF, mem_pullbackPF, isClassicalPF_iff_isPullbackPF]

/-- When `n < m`, there are no classical `(m, n)`-parking functions (`|PF_{m,n}| = 0`). -/
theorem card_classicalPF_of_gt {m n : ℕ} (h : n < m) : (classicalPF m n).card = 0 := by
  rw [classicalPF_eq_pullbackPF]; exact card_pullbackPF_of_gt 0 (n - 1) h

private theorem card_filter_le_spot {n : ℕ} (b : Fin n) :
    (Finset.univ.filter fun s : Fin n ↦ s ≤ b).card = (b : ℕ) + 1 := by
  rw [← Finset.card_range ((b : ℕ) + 1)]
  refine Finset.card_bij (fun s _ ↦ s.1)
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) b.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ by by_cases hp : p x <;> simp [hx, hp]⟩
  · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- **Equivalence with prefix-count parking functions**: on `n` cars and `n` spots, sequential
classical parking succeeds if and only if `α` satisfies `Combinatorics.IsParkingFunction`. -/
theorem isClassicalPF_self_iff_isParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    IsClassicalPF α ↔ Combinatorics.IsParkingFunction α := by
  rw [isClassicalPF_iff_isPullbackPF]
  constructor
  · intro h
    obtain ⟨pos, hpos⟩ := isPullbackPF_iff.mp h
    let e : Equiv.Perm (Fin n) :=
      Equiv.ofBijective pos (Finite.injective_iff_bijective.mp
        (injective_of_pullbackPositions_eq_some hpos))
    refine (Combinatorics.isParkingFunction_iff_exists_perm_le α).mpr ⟨e.symm, fun i ↦ ?_⟩
    have hc := (pullbackPositions_eq_some_iff.mp hpos) (e.symm i)
    have hle : (α (e.symm i) : ℕ) ≤ (pos (e.symm i) : ℕ) := by
      simpa using (pullbackStep_bounds hc).1
    have hpos_eq : pos (e.symm i) = i := e.apply_symm_apply i
    rw [hpos_eq] at hle
    exact hle
  · intro hpf
    rw [isPullbackPF_iff, pullbackPositions_def]
    suffices ∀ (t : ℕ) (ht : t ≤ n), ∃ prev : Fin t → Fin n,
        pullbackPrefix 0 (n - 1) α t ht = some prev from this n le_rfl
    intro t
    induction t with
    | zero => exact fun _ ↦ ⟨Fin.elim0, rfl⟩
    | succ t ih =>
      intro ht
      have ht' : t ≤ n := Nat.le_of_succ_le ht
      obtain ⟨prev, hprev⟩ := ih ht'
      let occ := Finset.univ.image prev
      let c : Fin n := ⟨t, ht⟩
      by_cases hstep : (pullbackStep 0 (n - 1) occ (α c)).isSome
      · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hstep
        exact ⟨Fin.snoc prev s, by simp [pullbackPrefix_succ, hprev, occ, c, hs]⟩
      · exfalso
        have hnone := Option.not_isSome_iff_eq_none.mp hstep
        let E := Finset.univ.filter fun s : Fin n ↦ s ∉ occ
        have hE : E.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have huniv : occ = Finset.univ := by
            ext s
            simp only [Finset.mem_univ, iff_true]
            by_contra hs
            exact Finset.notMem_empty s (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
          have hcard : occ.card ≤ t := by
            simpa [occ] using Finset.card_image_le (f := prev) (s := Finset.univ)
          rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        let b := E.max' hE
        have hb_not : b ∉ occ := (Finset.mem_filter.mp (Finset.max'_mem E hE)).2
        have hb_max : ∀ s : Fin n, b < s → s ∈ occ := fun s hbs ↦ by
          by_contra hs
          exact not_lt_of_ge (Finset.le_max' E s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))
            hbs
        have hb_lt_c : b < α c := by
          by_contra hle
          exact hb_not (pullbackStep_eq_none_iff.mp hnone b (by omega) (by omega))
        have hprev_iff := (pullbackPrefix_eq_some_iff ht').mp hprev
        have hubar : ∀ u : Fin t, b < prev u → b < α (Fin.castLE ht' u) := fun u hbu ↦
          (pullbackStep_gt_barrier_iff
            (fun h ↦ hb_not (Finset.image_subset_image (Finset.subset_univ _) h))
            (hprev_iff u) (ne_of_gt hbu)).mpr hbu
        let R := Finset.univ.filter fun s : Fin n ↦ b < s
        let U := Finset.univ.filter fun u : Fin t ↦ b < prev u
        have hR_sub : R ⊆ U.image prev := fun s hs ↦ by
          have hbs : b < s := (Finset.mem_filter.mp hs).2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hb_max s hbs)
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hbs⟩, rfl⟩
        have hR_le_U : R.card ≤ U.card := (Finset.card_le_card hR_sub).trans Finset.card_image_le
        let bigCars : Finset (Fin n) := insert c (U.image (Fin.castLE ht'))
        have hc_notMem : c ∉ U.image (Fin.castLE ht') := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro u _ heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castLE, c] at hv; omega
        have hbig_card : bigCars.card = U.card + 1 := by
          rw [Finset.card_insert_of_notMem hc_notMem,
            Finset.card_image_of_injective _ (Fin.castLE_injective ht')]
        have hbig_sub : bigCars ⊆ Finset.univ.filter fun i : Fin n ↦ b < α i := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.mp hi with rfl | hmem
          · exact hb_lt_c
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
            exact hubar u (Finset.mem_filter.mp hu).2
        have hgt_card : R.card + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ b < α i).card :=
          (Nat.add_le_add_right hR_le_U 1).trans (hbig_card ▸ Finset.card_le_card hbig_sub)
        have hR_part : (b : ℕ) + 1 + R.card = n := by
          have h := card_filter_add_card_filter_not (Finset.univ : Finset (Fin n)) (· ≤ b)
          have hneg : (Finset.univ.filter fun s : Fin n ↦ ¬ s ≤ b) = R := by ext s; simp [R, not_le]
          rwa [card_filter_le_spot b, hneg, Finset.card_univ, Fintype.card_fin] at h
        have hα_part :
            (Finset.univ.filter fun i : Fin n ↦ α i ≤ b).card +
              (Finset.univ.filter fun i : Fin n ↦ b < α i).card = n := by
          have h := card_filter_add_card_filter_not (Finset.univ : Finset (Fin n)) (fun i ↦ α i ≤ b)
          have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬ α i ≤ b) =
              Finset.univ.filter fun i : Fin n ↦ b < α i := by ext i; simp [not_le]
          rwa [hneg, Finset.card_univ, Fintype.card_fin] at h
        have hpf_b := Combinatorics.isParkingFunction_iff.mp hpf b
        omega

/-- On `m = n`, `classicalPF n n` coincides with `Combinatorics.parkingFunctions n`. -/
theorem classicalPF_self_eq_parkingFunctions (n : ℕ) :
    classicalPF n n = Combinatorics.parkingFunctions n := by
  ext α
  simp only [mem_classicalPF, Combinatorics.mem_parkingFunctions,
    isClassicalPF_self_iff_isParkingFunction]

/-- Single-car `k`-Naples parking step on `n` spots: parks at `a` if unoccupied, else checks up to
`k` spots behind `a`, else scans forward unboundedly for the first unoccupied spot after `a`. -/
def naplesStep {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (a : Fin n) : Option (Fin n) :=
  let back := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k ≤ (s : ℕ) ∧ s ≤ a
  if hb : back.Nonempty then some (back.max' hb)
  else
    let fwd := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s
    if hf : fwd.Nonempty then some (fwd.min' hf) else none

/-- Definitional unfolding of `naplesStep`. -/
theorem naplesStep_def {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (a : Fin n) :
    naplesStep k occ a =
      let back := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k ≤ (s : ℕ) ∧ s ≤ a
      if hb : back.Nonempty then some (back.max' hb)
      else
        let fwd := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s
        if hf : fwd.Nonempty then some (fwd.min' hf) else none := rfl

/-- Whenever `n - 1 ≤ ℓ`, `naplesStep k` agrees with `pullbackStep k ℓ`. -/
theorem naplesStep_eq_pullbackStep_of_ge {n ℓ : ℕ} (k : ℕ) (hℓ : n - 1 ≤ ℓ)
    (occ : Finset (Fin n)) (a : Fin n) :
    naplesStep k occ a = pullbackStep k ℓ occ a := by
  have hfwd :
      (Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s ∧ (s : ℕ) ≤ (a : ℕ) + ℓ) =
        Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s := by
    ext s
    have hs : (s : ℕ) ≤ (a : ℕ) + ℓ := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, and_true]
  simp only [naplesStep_def, pullbackStep_def, hfwd]

@[simp, grind =]
theorem naplesStep_eq_pullbackStep {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (a : Fin n) :
    naplesStep k occ a = pullbackStep k (n - 1) occ a :=
  naplesStep_eq_pullbackStep_of_ge k le_rfl occ a

/-- Final parking positions of all `m` cars under the `k`-Naples parking rule. -/
def naplesPositions {m n : ℕ} (k : ℕ) (α : Fin m → Fin n) : Option (Fin m → Fin n) :=
  stepPrefix (fun _ ↦ naplesStep k) α m le_rfl

@[simp, grind =]
theorem naplesPositions_eq_pullbackPositions {m n : ℕ} (k : ℕ) (α : Fin m → Fin n) :
    naplesPositions k α = pullbackPositions k (n - 1) α :=
  stepPrefix_eq_pullbackPrefix (fun _ ↦ naplesStep_eq_pullbackStep k) α m le_rfl

/-- A preference tuple `α : Fin m → Fin n` is a `k`-Naples `(m, n)`-parking function if all `m` cars
park successfully under the `k`-Naples parking rule. -/
def IsKNaplesPF {m n : ℕ} (k : ℕ) (α : Fin m → Fin n) : Prop :=
  (naplesPositions k α).isSome

/-- Definitional unfolding of `IsKNaplesPF`. -/
theorem isKNaplesPF_def {m n : ℕ} (k : ℕ) (α : Fin m → Fin n) :
    IsKNaplesPF k α = ((naplesPositions k α).isSome = true) := rfl

/-- Equivalence of `IsKNaplesPF k` with `IsPullbackPF k ℓ` whenever `n - 1 ≤ ℓ`. -/
theorem isKNaplesPF_iff_isPullbackPF {m n ℓ : ℕ} (k : ℕ) (hℓ : n - 1 ≤ ℓ) (α : Fin m → Fin n) :
    IsKNaplesPF k α ↔ IsPullbackPF k ℓ α := by
  simp only [isKNaplesPF_def, isPullbackPF_def, naplesPositions, pullbackPositions_def,
    stepPrefix_eq_pullbackPrefix (fun _ ↦ naplesStep_eq_pullbackStep_of_ge k hℓ)]

/-- Decidability instance for `IsKNaplesPF`. -/
instance instDecidableIsKNaplesPF {m n : ℕ} (k : ℕ) (α : Fin m → Fin n) :
    Decidable (IsKNaplesPF k α) :=
  inferInstanceAs (Decidable ((naplesPositions k α).isSome = true))

/-- The finset `PF_{m,n}(k)` of `k`-Naples `(m, n)`-parking functions. -/
def kNaplesPF (m n k : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter (IsKNaplesPF k)

/-- Definitional unfolding of `kNaplesPF`. -/
theorem kNaplesPF_def (m n k : ℕ) :
    kNaplesPF m n k = Finset.univ.filter (IsKNaplesPF k) := rfl

@[simp, grind =]
theorem mem_kNaplesPF {m n k : ℕ} {α : Fin m → Fin n} :
    α ∈ kNaplesPF m n k ↔ IsKNaplesPF k α := by simp [kNaplesPF_def]

/-- The finset `PF_n(k) = PF_{n,n}(k)` of `k`-Naples parking functions of length `n`. -/
def kNaplesPFSelf (n k : ℕ) : Finset (Fin n → Fin n) :=
  kNaplesPF n n k

/-- Definitional unfolding of `kNaplesPFSelf`. -/
theorem kNaplesPFSelf_def (n k : ℕ) : kNaplesPFSelf n k = kNaplesPF n n k := rfl

@[simp, grind =]
theorem mem_kNaplesPFSelf {n k : ℕ} {α : Fin n → Fin n} :
    α ∈ kNaplesPFSelf n k ↔ IsKNaplesPF k α := mem_kNaplesPF

/-- Specializing `ℓ = n - 1` in `PF_{m,n}(k, ℓ)` yields `PF_{m,n}(k)`. -/
theorem kNaplesPF_eq_pullbackPF (m n k : ℕ) :
    kNaplesPF m n k = pullbackPF m n k (n - 1) := by
  ext α; simp only [mem_kNaplesPF, mem_pullbackPF, isKNaplesPF_iff_isPullbackPF k le_rfl]

/-- Specializing any `ℓ ≥ n - 1` in `PF_{m,n}(k, ℓ)` yields `PF_{m,n}(k)`. -/
theorem kNaplesPF_eq_pullbackPF_of_ge {m n k ℓ : ℕ} (hℓ : n - 1 ≤ ℓ) :
    kNaplesPF m n k = pullbackPF m n k ℓ := by
  ext α; simp only [mem_kNaplesPF, mem_pullbackPF, isKNaplesPF_iff_isPullbackPF k hℓ]

@[simp, grind =]
theorem kNaplesPF_zero (m n : ℕ) : kNaplesPF m n 0 = classicalPF m n := by
  rw [kNaplesPF_eq_pullbackPF, classicalPF_eq_pullbackPF]

@[simp, grind =]
theorem kNaplesPFSelf_zero (n : ℕ) : kNaplesPFSelf n 0 = classicalPF n n :=
  kNaplesPF_zero n n

/-- A preference tuple `α : Fin m → Fin n` is an `ℓ`-interval `(m, n)`-parking function if all `m`
cars park under the `(0, ℓ)`-pullback rule. -/
def IsIntervalPF {m n : ℕ} (ℓ : ℕ) (α : Fin m → Fin n) : Prop :=
  IsPullbackPF 0 ℓ α

/-- Definitional unfolding of `IsIntervalPF`. -/
theorem isIntervalPF_def {m n : ℕ} (ℓ : ℕ) (α : Fin m → Fin n) :
    IsIntervalPF ℓ α = IsPullbackPF 0 ℓ α := rfl

@[simp, grind =]
theorem isIntervalPF_iff {m n : ℕ} {ℓ : ℕ} {α : Fin m → Fin n} :
    IsIntervalPF ℓ α ↔ ∃ pos : Fin m → Fin n, pullbackPositions 0 ℓ α = some pos :=
  isPullbackPF_iff

/-- Decidability instance for `IsIntervalPF`. -/
instance instDecidableIsIntervalPF {m n : ℕ} (ℓ : ℕ) (α : Fin m → Fin n) :
    Decidable (IsIntervalPF ℓ α) :=
  inferInstanceAs (Decidable (IsPullbackPF 0 ℓ α))

/-- The finset of `ℓ`-interval `(m, n)`-parking functions. -/
def intervalPF (m n ℓ : ℕ) : Finset (Fin m → Fin n) :=
  pullbackPF m n 0 ℓ

/-- Definitional unfolding of `intervalPF`. -/
theorem intervalPF_def (m n ℓ : ℕ) : intervalPF m n ℓ = pullbackPF m n 0 ℓ := rfl

@[simp, grind =]
theorem mem_intervalPF {m n ℓ : ℕ} {α : Fin m → Fin n} :
    α ∈ intervalPF m n ℓ ↔ IsPullbackPF 0 ℓ α := mem_pullbackPF

/-- The `(n - 1)`-interval `(m, n)`-parking functions coincide with classical `(m, n)`-parking
functions. -/
theorem intervalPF_sub_one (m n : ℕ) : intervalPF m n (n - 1) = classicalPF m n :=
  (classicalPF_eq_pullbackPF m n).symm

/-- A preference tuple `α : Fin m → Fin n` is a vacillating `(m, n)`-parking function if all `m`
cars park under the `(1, 1)`-pullback rule. -/
def IsVacillatingPF {m n : ℕ} (α : Fin m → Fin n) : Prop :=
  IsPullbackPF 1 1 α

/-- Definitional unfolding of `IsVacillatingPF`. -/
theorem isVacillatingPF_def {m n : ℕ} (α : Fin m → Fin n) :
    IsVacillatingPF α = IsPullbackPF 1 1 α := rfl

@[simp, grind =]
theorem isVacillatingPF_iff {m n : ℕ} {α : Fin m → Fin n} :
    IsVacillatingPF α ↔ ∃ pos : Fin m → Fin n, pullbackPositions 1 1 α = some pos :=
  isPullbackPF_iff

/-- Decidability instance for `IsVacillatingPF`. -/
instance instDecidableIsVacillatingPF {m n : ℕ} (α : Fin m → Fin n) :
    Decidable (IsVacillatingPF α) :=
  inferInstanceAs (Decidable (IsPullbackPF 1 1 α))

/-- The finset `VPF_{m,n} = PF_{m,n}(1, 1)` of vacillating `(m, n)`-parking functions. -/
def vacillatingPF (m n : ℕ) : Finset (Fin m → Fin n) :=
  pullbackPF m n 1 1

/-- Definitional unfolding of `vacillatingPF`. -/
theorem vacillatingPF_def (m n : ℕ) : vacillatingPF m n = pullbackPF m n 1 1 := rfl

@[simp, grind =]
theorem mem_vacillatingPF {m n : ℕ} {α : Fin m → Fin n} :
    α ∈ vacillatingPF m n ↔ IsPullbackPF 1 1 α := mem_pullbackPF

/-- The finset `VPF_n = VPF_{n,n}` of vacillating parking functions of length `n`. -/
def vacillatingPFSelf (n : ℕ) : Finset (Fin n → Fin n) :=
  vacillatingPF n n

/-- Definitional unfolding of `vacillatingPFSelf`. -/
theorem vacillatingPFSelf_def (n : ℕ) : vacillatingPFSelf n = vacillatingPF n n := rfl

@[simp, grind =]
theorem mem_vacillatingPFSelf {n : ℕ} {α : Fin n → Fin n} :
    α ∈ vacillatingPFSelf n ↔ IsPullbackPF 1 1 α := mem_pullbackPF

/-- Final parking positions under car-specific `(k_i, ℓ_i)`-pullback tolerances. -/
def heterogeneousPullbackPositions {m n : ℕ} (kVec ℓVec : Fin m → ℕ) (α : Fin m → Fin n) :
    Option (Fin m → Fin n) :=
  stepPrefix (fun c ↦ pullbackStep (kVec c) (ℓVec c)) α m le_rfl

/-- Car-specific heterogeneous pullback parking function predicate, where car `c` may check up to
`kVec c` spots behind `α c` and up to `ℓVec c` spots ahead of `α c`. -/
def IsHeterogeneousPullbackPF {m n : ℕ} (kVec ℓVec : Fin m → ℕ) (α : Fin m → Fin n) : Prop :=
  (heterogeneousPullbackPositions kVec ℓVec α).isSome

/-- Definitional unfolding of `IsHeterogeneousPullbackPF`. -/
theorem isHeterogeneousPullbackPF_def {m n : ℕ} (kVec ℓVec : Fin m → ℕ) (α : Fin m → Fin n) :
    IsHeterogeneousPullbackPF kVec ℓVec α =
      ((heterogeneousPullbackPositions kVec ℓVec α).isSome = true) := rfl

/-- Decidability instance for `IsHeterogeneousPullbackPF`. -/
instance instDecidableIsHeterogeneousPullbackPF {m n : ℕ} (kVec ℓVec : Fin m → ℕ)
    (α : Fin m → Fin n) : Decidable (IsHeterogeneousPullbackPF kVec ℓVec α) :=
  inferInstanceAs (Decidable ((heterogeneousPullbackPositions kVec ℓVec α).isSome = true))

@[simp]
theorem isHeterogeneousPullbackPF_const {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    IsHeterogeneousPullbackPF (fun _ ↦ k) (fun _ ↦ ℓ) α ↔ IsPullbackPF k ℓ α := by
  simp only [isHeterogeneousPullbackPF_def, isPullbackPF_def, heterogeneousPullbackPositions,
    pullbackPositions_def, stepPrefix_eq_pullbackPrefix (fun _ _ _ ↦ rfl)]

/-- Setting `kVec = 0` and `ℓVec = fun _ ↦ ℓ` recovers `ℓ`-interval `(m, n)`-parking functions. -/
@[simp]
theorem isHeterogeneousPullbackPF_zero_const {m n : ℕ} (ℓ : ℕ) (α : Fin m → Fin n) :
    IsHeterogeneousPullbackPF 0 (fun _ ↦ ℓ) α ↔ IsIntervalPF ℓ α :=
  isHeterogeneousPullbackPF_const 0 ℓ α

/-! ### Concrete benchmark examples -/

/-- Concrete example `(1, 4, 3, 2) ∈ PF_{4,4}` (`![0, 3, 2, 1] ∈ classicalPF 4 4`). -/
theorem mem_classicalPF_example : (![0, 3, 2, 1] : Fin 4 → Fin 4) ∈ classicalPF 4 4 := by
  rw [mem_classicalPF]; decide

/-- Concrete non-example `(1, 4, 4) ∉ PF_{3,4}` (`![0, 3, 3] ∉ classicalPF 3 4`). -/
theorem notMem_classicalPF_example : (![0, 3, 3] : Fin 3 → Fin 4) ∉ classicalPF 3 4 := by
  rw [mem_classicalPF]; decide

/-- Concrete non-example `(1, 1, 1) ∉ IPF_{3,3}(1)` (`![0, 0, 0] ∉ intervalPF 3 3 1`). -/
theorem notMem_intervalPF_example : (![0, 0, 0] : Fin 3 → Fin 3) ∉ intervalPF 3 3 1 := by
  rw [mem_intervalPF]; decide

/-- Concrete example `(3, 2, 3, 1) ∈ PF_{4,5}(1, 2)` (`![2, 1, 2, 0] ∈ pullbackPF 4 5 1 2`). -/
theorem mem_pullbackPF_example : (![2, 1, 2, 0] : Fin 4 → Fin 5) ∈ pullbackPF 4 5 1 2 := by
  rw [mem_pullbackPF]; decide

/-- Exact parking outcome `O(3, 2, 3, 1) = (4, 2, 1, 3, 0)` under the `(1, 2)`-pullback rule on
`5` spots. -/
theorem pullbackOutcome_example :
    pullbackOutcome 1 2 (![2, 1, 2, 0] : Fin 4 → Fin 5) = some ![4, 2, 1, 3, 0] := by
  decide

/-- Concrete non-example `(3, 2, 2, 1) ∉ PF_{4,5}(1, 2)` (`![2, 1, 1, 0] ∉ pullbackPF 4 5 1 2`). -/
theorem notMem_pullbackPF_example : (![2, 1, 1, 0] : Fin 4 → Fin 5) ∉ pullbackPF 4 5 1 2 := by
  rw [mem_pullbackPF]; decide

end Papers.arxiv_2503_17256
