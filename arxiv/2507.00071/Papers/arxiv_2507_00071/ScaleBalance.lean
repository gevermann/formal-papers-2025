module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_00071.Compositions
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Interval Multiplicities, Geometric Scale Balance, Mode Enumerations, and First Symbol Rule

Interval multiplicities, unit-circle polygon balance, Burnside mode-class counts, First Symbol
Rule symbolic factor scales, and 12-TET enumerations, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_00071.intervalCount`, `Papers.arxiv_2507_00071.ionianScale`,
  `Papers.arxiv_2507_00071.melodicMinorScale`, `Papers.arxiv_2507_00071.neapolitanScale`,
  `Papers.arxiv_2507_00071.hexatonicScale`, `Papers.arxiv_2507_00071.card_five_wholeTones_12`,
  `Papers.arxiv_2507_00071.card_atLeast_five_wholeTones_12`.
* `Papers.arxiv_2507_00071.scaleVertex`, `Papers.arxiv_2507_00071.centerOfBalance`,
  `Papers.arxiv_2507_00071.scaleBalance`, `Papers.arxiv_2507_00071.IsBalancedScale`,
  `Papers.arxiv_2507_00071.balancedScales12`, `Papers.arxiv_2507_00071.card_balancedScales12`,
  `Papers.arxiv_2507_00071.transversalDim_balancedScales12`.
* `Papers.arxiv_2507_00071.singleModeScales12`,
  `Papers.arxiv_2507_00071.mul_transversalDim_compositionsOfLength`,
  `Papers.arxiv_2507_00071.transversalDim_univ_12`,
  `Papers.arxiv_2507_00071.firstSymbolRuleFactor`,
  `Papers.arxiv_2507_00071.firstSymbolRuleScales`, `TauCeti.thueMorse`,
  `Papers.arxiv_2507_00071.avoidLengthCount`, `Papers.arxiv_2507_00071.avoidCount`,
  `Papers.arxiv_2507_00071.counts_minor_major_thirds_12`.

## Source correspondence & formalization notes

* `arXiv:2507.00071v1` (`RFS.tex`, Sections 3.3.4, 3.5.1, 3.5.2, 3.6.5, and Examples 1, 2, 6, 8,
  and 9).
* Source notation note (`RFS.tex`, Section 3.5.2 vs. Example 2): Section 3.5.2 defines vector
  center `\mathbf{b}(s) ∈ [-1, 1]^2` and scalar `b(s) = ‖\mathbf{b}(s)‖`; displays (21)–(30) write
  `\mathbf{b}(s)` in scalar bounds `(j - 1)/10 < b(s) ≤ j/10` referring to `b(s)`.
-/

public section
namespace Papers.arxiv_2507_00071

private lemma blocks_injective {n : ℕ} : Function.Injective (@Composition.blocks n) :=
  fun _ _ h ↦ Composition.ext h
private def blockOrbit (l : List ℕ) : Finset (List ℕ) :=
  (Finset.range (max l.length 1)).image (fun m ↦ l.rotate m)
private lemma image_blocks_modeOrbit {n : ℕ} (s : Composition n) :
    (modeOrbit s).image Composition.blocks = blockOrbit s.blocks := by
  rw [modeOrbit_def, Finset.image_image]; ext l
  simp [blockOrbit, Function.comp_apply, iterate_cyclicShift_blocks]
private lemma mem_modeOrbit_iff_blocks {n : ℕ} {s t : Composition n} :
    t ∈ modeOrbit s ↔ t.blocks ∈ blockOrbit s.blocks := by
  rw [← image_blocks_modeOrbit, Finset.mem_image]
  exact ⟨fun h ↦ ⟨t, h, rfl⟩, fun ⟨_, hu, hblk⟩ ↦ blocks_injective hblk ▸ hu⟩
private lemma transversalDim_eq_card_image_blockOrbit {n : ℕ} (A : Finset (Composition n)) :
    transversalDim A = ((A.image Composition.blocks).image blockOrbit).card := by
  rw [transversalDim_def, ← Finset.card_image_of_injective (A.image modeOrbit)
    (fun _ _ h ↦ Finset.image_injective blocks_injective h), Finset.image_image,
    Finset.image_image]
  congr 1; ext x; simp [Function.comp_apply, image_blocks_modeOrbit]

/-! ### Section 3.5.1 & Example 1: Interval multiplicities and whole-tone enumerations -/

/-- Multiplicity `χ_m(s)` of the interval size `m` among the blocks of `s : Composition n`. -/
def intervalCount {n : ℕ} (m : ℕ) (s : Composition n) : ℕ := s.blocks.count m
/-- Unapplied definition of `intervalCount`. -/
theorem intervalCount_def {n : ℕ} (m : ℕ) (s : Composition n) :
    intervalCount m s = s.blocks.count m := by rfl
/-- Interval multiplicities are invariant under `cyclicShift`. -/
@[simp] theorem intervalCount_cyclicShift {n : ℕ} (m : ℕ) (s : Composition n) :
    intervalCount m (cyclicShift s) = intervalCount m s := by
  simp only [intervalCount_def, cyclicShift_blocks]
  exact (List.rotate_perm s.blocks 1).count_eq m
/-- Interval multiplicities are constant across every mode orbit. -/
theorem intervalCount_eq_of_mem_modeOrbit {n : ℕ} (m : ℕ) {s t : Composition n}
    (ht : t ∈ modeOrbit s) : intervalCount m t = intervalCount m s := by
  rcases mem_modeOrbit_iff_exists_nat.mp ht with ⟨k, rfl⟩; clear ht
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', intervalCount_cyclicShift, ih]
private lemma mul_count_le_sum (m : ℕ) : ∀ l : List ℕ, m * l.count m ≤ l.sum
  | [] => by simp
  | a :: l => by
    have := mul_count_le_sum m l; by_cases h : a = m
    · subst h; simp only [List.count_cons_self, List.sum_cons]; ring_nf; omega
    · rw [List.count_cons_of_ne h, List.sum_cons]; omega
/-- The total contribution `m * intervalCount m s` cannot exceed `n`. -/
theorem mul_intervalCount_le {n : ℕ} (m : ℕ) (s : Composition n) :
    m * intervalCount m s ≤ n := (mul_count_le_sum m s.blocks).trans_eq s.blocks_sum
private lemma eq_replicate_of_mul_count_eq_sum (m : ℕ) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → m * l.count m = l.sum → l = List.replicate (l.count m) m
  | [], _, _ => by simp
  | a :: l, hpos, heq => by
    have := hpos a List.mem_cons_self; have := mul_count_le_sum m l; by_cases ham : a = m
    · subst ham; simp only [List.count_cons_self, List.sum_cons] at heq ⊢
      rw [List.replicate_succ, ← eq_replicate_of_mul_count_eq_sum a
        (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) (by ring_nf at heq; omega)]
    · rw [List.count_cons_of_ne ham, List.sum_cons] at heq; omega
/-- The Ionian (major) scale `(2, 2, 1, 2, 2, 2, 1)` in 12-TET. -/
@[expose] def ionianScale : Composition 12 := ⟨[2, 2, 1, 2, 2, 2, 1], by decide, by decide⟩
/-- The ascending Melodic Minor scale `(2, 1, 2, 2, 2, 2, 1)` in 12-TET. -/
@[expose] def melodicMinorScale : Composition 12 := ⟨[2, 1, 2, 2, 2, 2, 1], by decide, by decide⟩
/-- The Neapolitan scale `(1, 2, 2, 2, 2, 2, 1)` in 12-TET. -/
@[expose] def neapolitanScale : Composition 12 := ⟨[1, 2, 2, 2, 2, 2, 1], by decide, by decide⟩
/-- The whole-tone Hexatonic scale `(2, 2, 2, 2, 2, 2)` in 12-TET. -/
@[expose] def hexatonicScale : Composition 12 := ⟨[2, 2, 2, 2, 2, 2], by decide, by decide⟩
/-- The Ionian scale has `2` semitones (`1`-intervals). -/
@[simp] theorem intervalCount_one_ionianScale : intervalCount 1 ionianScale = 2 := by
  rw [intervalCount_def]; rfl
/-- The Ionian scale has `5` whole tones (`2`-intervals). -/
@[simp] theorem intervalCount_two_ionianScale : intervalCount 2 ionianScale = 5 := by
  rw [intervalCount_def]; rfl
/-- The Ionian scale has `0` intervals of size `m ≥ 3`. -/
theorem intervalCount_ionianScale_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    intervalCount m ionianScale = 0 := by
  rw [intervalCount_def, List.count_eq_zero]; intro hmem
  change m ∈ [2, 2, 1, 2, 2, 2, 1] at hmem; simp only [List.mem_cons, List.not_mem_nil] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> omega
private lemma filter_ne_two_sum_and_len :
    ∀ l : List ℕ, (l.filter (· != 2)).sum + 2 * l.count 2 = l.sum ∧
      (l.filter (· != 2)).length + l.count 2 = l.length
  | [] => by simp
  | a :: l => by
    rcases filter_ne_two_sum_and_len l with ⟨hsum, hlen⟩; by_cases ha : a = 2
    · subst ha; simp only [bne_self_eq_false, List.filter_cons_of_neg, Bool.false_eq_true,
        not_false_eq_true, List.count_cons_self, List.sum_cons, List.length_cons]; omega
    · simp only [List.filter_cons, bne_iff_ne.mpr ha, ↓reduceIte, List.count_cons_of_ne ha,
        List.sum_cons, List.length_cons]; omega
/-- A 12-TET scale has `5` whole tones if and only if it belongs to the mode orbits of the
Ionian, Melodic Minor, or Neapolitan scales. -/
theorem intervalCount_two_eq_five_iff (s : Composition 12) :
    intervalCount 2 s = 5 ↔
      s ∈ modeOrbit ionianScale ∪ modeOrbit melodicMinorScale ∪ modeOrbit neapolitanScale := by
  refine ⟨fun h5 ↦ ?_, fun hmem ↦ ?_⟩
  · rw [intervalCount_def] at h5
    rcases filter_ne_two_sum_and_len s.blocks with ⟨hsum, hlen⟩
    rw [s.blocks_sum, h5] at hsum; rw [h5] at hlen
    have hpos : ∀ x ∈ s.blocks.filter (· != 2), 0 < x :=
      fun _ hx ↦ s.blocks_pos (List.mem_of_mem_filter hx)
    have hne2 : ∀ x ∈ s.blocks.filter (· != 2), x ≠ 2 :=
      fun _ hx ↦ bne_iff_ne.mp (List.mem_filter.mp hx).2
    have hr : s.blocks.filter (· != 2) = [1, 1] := by
      rcases hf : s.blocks.filter (· != 2) with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp [hf] at hsum
      · simp only [hf, List.sum_cons, List.sum_nil] at hsum
        exact absurd (by omega : a = 2) (hne2 a (hf ▸ List.mem_cons_self))
      · have := hpos a (hf ▸ List.mem_cons_self)
        have := hpos b (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)
        simp only [hf, List.sum_cons, List.sum_nil] at hsum
        obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
        rfl
      · have := hpos a (hf ▸ List.mem_cons_self)
        have := hpos b (hf ▸ List.mem_cons_of_mem a List.mem_cons_self)
        have := hpos c (hf ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
        simp only [hf, List.sum_cons] at hsum; omega
    have hlen7 : s.blocks.length = 7 := by rw [hr] at hlen; simpa using hlen.symm
    have h12 : ∀ x ∈ s.blocks, x = 1 ∨ x = 2 := fun x hx ↦ by
      by_cases hx2 : x = 2
      · exact Or.inr hx2
      · have hm : x ∈ [1, 1] := hr ▸ List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hx2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; exact Or.inl (hm.elim id id)
    let i₀ := s.blocks.idxOf 1
    have hi₀ : i₀ < s.blocks.length :=
      List.idxOf_lt_length_of_mem (List.mem_of_mem_filter (p := (· != 2)) (by rw [hr]; simp))
    let s' := (cyclicShift^[i₀]) s
    have hs_mem : s ∈ modeOrbit s' :=
      mem_modeOrbit_comm.mp (mem_modeOrbit_iff_exists_nat.mpr ⟨i₀, rfl⟩)
    have hs'_len : s'.blocks.length = 7 := by simp [s', hlen7]
    have hs'_sum : s'.blocks.sum = 12 := s'.blocks_sum
    have hs'_0 : s'.blocks[0]'(by omega) = 1 := by
      simp [s', List.getElem_rotate, Nat.mod_eq_of_lt hi₀, i₀]
    suffices hs' : s' ∈ modeOrbit ionianScale ∪ modeOrbit melodicMinorScale ∪
        modeOrbit neapolitanScale by
      simp only [Finset.mem_union] at hs' ⊢
      exact hs'.elim (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl (modeOrbit_eq_of_mem h ▸ hs_mem)))
        fun h ↦ Or.inl (Or.inr (modeOrbit_eq_of_mem h ▸ hs_mem)))
        fun h ↦ Or.inr (modeOrbit_eq_of_mem h ▸ hs_mem)
    simp only [Finset.mem_union, mem_modeOrbit_iff_blocks]
    rcases hl' : s'.blocks with
      _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, r⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [hl', List.length_cons, List.length_nil] at hs'_len; try omega
    obtain rfl : r = [] := by simpa using hs'_len
    obtain rfl : x₀ = 1 := by simpa [hl'] using hs'_0
    have mem' : ∀ x ∈ [1, x₁, x₂, x₃, x₄, x₅, x₆], x = 1 ∨ x = 2 := fun x hx ↦
      h12 x (List.mem_rotate.mp (by rw [← iterate_cyclicShift_blocks i₀ s]; exact hl' ▸ hx))
    have hx1 := mem' x₁ (by simp); have hx2 := mem' x₂ (by simp); have hx3 := mem' x₃ (by simp)
    have hx4 := mem' x₄ (by simp); have hx5 := mem' x₅ (by simp); have hx6 := mem' x₆ (by simp)
    simp only [hl', List.sum_cons, List.sum_nil] at hs'_sum
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> rcases hx3 with rfl | rfl <;>
      rcases hx4 with rfl | rfl <;> rcases hx5 with rfl | rfl <;> rcases hx6 with rfl | rfl <;>
      first | omega | decide
  · simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · rw [intervalCount_eq_of_mem_modeOrbit 2 h1, intervalCount_two_ionianScale]
    · rw [intervalCount_eq_of_mem_modeOrbit 2 h2, intervalCount_def]; rfl
    · rw [intervalCount_eq_of_mem_modeOrbit 2 h3, intervalCount_def]; rfl
/-- There are `21` scales in `Composition 12` with `5` whole tones (`intervalCount 2 s = 5`). -/
theorem card_five_wholeTones_12 :
    (Finset.univ.filter (fun s : Composition 12 ↦ intervalCount 2 s = 5)).card = 21 := by
  rw [show Finset.univ.filter (fun s : Composition 12 ↦ intervalCount 2 s = 5) =
      modeOrbit ionianScale ∪ modeOrbit melodicMinorScale ∪ modeOrbit neapolitanScale by
        ext s; simp [intervalCount_two_eq_five_iff],
    ← Finset.card_image_of_injective _ blocks_injective]
  simp only [Finset.image_union, image_blocks_modeOrbit]; decide
/-- A 12-TET scale has at least `5` whole tones if and only if it has `5` whole tones or equals
`hexatonicScale`. -/
theorem five_le_intervalCount_two_iff (s : Composition 12) :
    5 ≤ intervalCount 2 s ↔ intervalCount 2 s = 5 ∨ s = hexatonicScale := by
  refine ⟨fun h5 ↦ ?_, fun h ↦ h.elim (by omega) fun hr ↦ by rw [hr, intervalCount_def]; decide⟩
  have hle := mul_intervalCount_le 2 s
  rcases (by omega : intervalCount 2 s = 5 ∨ intervalCount 2 s = 6) with h5' | h6
  · exact Or.inl h5'
  · right; apply Composition.ext; rw [intervalCount_def] at h6
    have hrep := eq_replicate_of_mul_count_eq_sum 2 (fun _ hx ↦ s.blocks_pos hx)
      (by rw [h6, s.blocks_sum])
    rw [h6] at hrep; exact hrep
/-- There are `22` scales in `Composition 12` with at least `5` whole tones. -/
theorem card_atLeast_five_wholeTones_12 :
    (Finset.univ.filter (fun s : Composition 12 ↦ 5 ≤ intervalCount 2 s)).card = 22 := by
  rw [show Finset.univ.filter (fun s : Composition 12 ↦ 5 ≤ intervalCount 2 s) =
      insert hexatonicScale (Finset.univ.filter (fun s : Composition 12 ↦ intervalCount 2 s = 5))
      by ext s; simp [five_le_intervalCount_two_iff, or_comm],
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide),
    card_five_wholeTones_12]

/-! ### Section 3.5.2 & Example 2: Geometric center of balance and 12-TET balance counts -/

private lemma sizeUpTo_eq_sum_take {n : ℕ} (s : Composition n) :
    ∀ {r : ℕ}, r ≤ s.length → s.sizeUpTo r = (s.blocks.take r).sum
  | 0, _ => by simp
  | r + 1, hr => by
    rw [s.sizeUpTo_succ (Nat.lt_of_succ_le hr), sizeUpTo_eq_sum_take s (Nat.le_of_succ_le hr),
      List.sum_take_succ _ _ (Nat.lt_of_succ_le hr)]
/-- Unit-circle polygon vertex `x^(r) = (sin(2π · sizeUpTo r / n), cos(2π · sizeUpTo r / n))`
of `s : Composition n` at index `r : Fin s.length`. -/
noncomputable def scaleVertex {n : ℕ} (s : Composition n) (r : Fin s.length) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sin (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n),
    Real.cos (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n)]
/-- Unapplied definition of `scaleVertex`. -/
theorem scaleVertex_def {n : ℕ} (s : Composition n) (r : Fin s.length) :
    scaleVertex s r = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.sin (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n),
        Real.cos (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n)] := by rfl
/-- First coordinate of `scaleVertex s r`. -/
@[simp] theorem scaleVertex_apply_zero {n : ℕ} (s : Composition n) (r : Fin s.length) :
    (scaleVertex s r).ofLp 0 = Real.sin (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n) := by rfl
/-- Second coordinate of `scaleVertex s r`. -/
@[simp] theorem scaleVertex_apply_one {n : ℕ} (s : Composition n) (r : Fin s.length) :
    (scaleVertex s r).ofLp 1 = Real.cos (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n) := by rfl
/-- Initial vertex `x^(1) = (0, 1)` at `r = 0` for `1 ≤ n`. -/
theorem scaleVertex_zero {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    scaleVertex s ⟨0, s.length_pos_iff.mpr (by omega)⟩ =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1] := by
  ext i; fin_cases i <;> simp [scaleVertex_def]
private lemma norm_sq_euclidean_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
/-- Every vertex `scaleVertex s r` lies on the Euclidean unit circle (`‖scaleVertex s r‖ = 1`). -/
@[simp] theorem norm_scaleVertex {n : ℕ} (s : Composition n) (r : Fin s.length) :
    ‖scaleVertex s r‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [norm_sq_euclidean_two, scaleVertex_apply_zero, scaleVertex_apply_one,
      Real.sin_sq_add_cos_sq, one_pow]
/-- Geometric center of balance `b_vec(s) = (1 / ℓ(s)) ∑_{r=0}^{ℓ(s)-1} x^(r)` in `ℝ²`. -/
noncomputable def centerOfBalance {n : ℕ} (s : Composition n) : EuclideanSpace ℝ (Fin 2) :=
  (s.length : ℝ)⁻¹ • ∑ r : Fin s.length, scaleVertex s r
/-- Unapplied definition of `centerOfBalance`. -/
theorem centerOfBalance_def {n : ℕ} (s : Composition n) :
    centerOfBalance s = (s.length : ℝ)⁻¹ • ∑ r : Fin s.length, scaleVertex s r := by rfl
private lemma centerOfBalance_ofLp {n : ℕ} (s : Composition n) (i : Fin 2) :
    (centerOfBalance s).ofLp i =
      (s.length : ℝ)⁻¹ * ∑ r : Fin s.length, (scaleVertex s r).ofLp i := by
  change (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)) (centerOfBalance s) i = _
  rw [centerOfBalance_def, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; rfl
/-- Scalar balance `b(s) = ‖centerOfBalance s‖`. -/
noncomputable def scaleBalance {n : ℕ} (s : Composition n) : ℝ := ‖centerOfBalance s‖
/-- Unapplied definition of `scaleBalance`. -/
theorem scaleBalance_def {n : ℕ} (s : Composition n) :
    scaleBalance s = ‖centerOfBalance s‖ := by rfl
/-- Scalar balance is always nonnegative. -/
theorem scaleBalance_nonneg {n : ℕ} (s : Composition n) : 0 ≤ scaleBalance s := norm_nonneg _
/-- Scalar balance is bounded above by `1`. -/
theorem scaleBalance_le_one {n : ℕ} (s : Composition n) : scaleBalance s ≤ 1 := by
  rw [scaleBalance_def, centerOfBalance_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s.length))]
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · simp [h0]
  · calc (s.length : ℝ)⁻¹ * ‖∑ r : Fin s.length, scaleVertex s r‖
        ≤ (s.length : ℝ)⁻¹ * ∑ r : Fin s.length, ‖scaleVertex s r‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (s.length : ℝ)⁻¹ * (s.length : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr hpos).ne'
/-- Both coordinates of `centerOfBalance s` lie in `[-1, 1]`. -/
theorem centerOfBalance_coord_mem_Icc {n : ℕ} (s : Composition n) (i : Fin 2) :
    centerOfBalance s i ∈ Set.Icc (-1) 1 := by
  have hn1 := norm_sq_euclidean_two (centerOfBalance s)
  have hle1 := pow_le_pow_left₀ (norm_nonneg _) (scaleBalance_le_one s) 2
  have hsq : (centerOfBalance s i) ^ 2 ≤ 1 ^ 2 := by
    fin_cases i
    · change ((centerOfBalance s).ofLp 0) ^ 2 ≤ 1 ^ 2
      nlinarith [sq_nonneg ((centerOfBalance s).ofLp 1)]
    · change ((centerOfBalance s).ofLp 1) ^ 2 ≤ 1 ^ 2
      nlinarith [sq_nonneg ((centerOfBalance s).ofLp 0)]
  exact abs_le.mp ((sq_le_sq.mp hsq).trans_eq abs_one)
private lemma head_add_sum_take_rotate :
    ∀ (l : List ℕ) (hl : 0 < l.length) {r : ℕ}, r < l.length →
      l[0]'hl + ((l.rotate 1).take r).sum = (l.take (r + 1)).sum
  | [], hl, _, _ => absurd hl (Nat.lt_irrefl 0)
  | a :: t, _, _, hr => by
    have hrot : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_eq_drop_append_take]
    simp [hrot, List.take_append_of_le_length (Nat.le_of_lt_succ hr)]
/-- Scalar balance `scaleBalance` is invariant under `cyclicShift` (mode invariance). -/
@[simp] theorem scaleBalance_cyclicShift {n : ℕ} (s : Composition n) :
    scaleBalance (cyclicShift s) = scaleBalance s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show cyclicShift s = s from Composition.ext (by rw [cyclicShift_blocks,
      s.blocks_eq_nil.mpr rfl, List.rotate_nil])]
  · have hk : 0 < s.length := s.length_pos_iff.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let θ : ℝ := 2 * Real.pi * (s.blocks[0]'hk : ℝ) / n
    let φ : Fin (cyclicShift s).length → ℝ :=
      fun r ↦ 2 * Real.pi * ((cyclicShift s).sizeUpTo r.1 : ℝ) / n
    have hcoord : ∀ g : ℝ → ℝ, (∀ x, g (2 * Real.pi + x) = g x) →
        (∑ r : Fin s.length, g (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n)) =
          ∑ r : Fin (cyclicShift s).length, g (θ + φ r) := fun g hper ↦ by
      have hsh : (∑ r : Fin s.length, g (2 * Real.pi * (s.sizeUpTo (r.1 + 1) : ℝ) / n)) =
          ∑ r : Fin s.length, g (2 * Real.pi * (s.sizeUpTo r.1 : ℝ) / n) := by
        rw [Fin.sum_univ_eq_sum_range (fun r ↦ g (2 * Real.pi * (s.sizeUpTo (r + 1) : ℝ) / n)),
          Fin.sum_univ_eq_sum_range (fun r ↦ g (2 * Real.pi * (s.sizeUpTo r : ℝ) / n))]
        rcases Nat.exists_eq_add_of_le' hk with ⟨m, hm⟩
        have hlen : s.sizeUpTo (m + 1) = n := hm ▸ s.sizeUpTo_length
        rw [hm, Finset.sum_range_succ,
          Finset.sum_range_succ' (fun r ↦ g (2 * Real.pi * (s.sizeUpTo r : ℝ) / n)) m, hlen,
          s.sizeUpTo_zero, Nat.cast_zero, mul_zero, zero_div, mul_div_cancel_right₀ _ hn_ne]
        simpa using hper 0
      rw [← hsh]; refine Fintype.sum_equiv (finCongr (cyclicShift_length s).symm) _ _ fun r ↦ ?_
      have hadd : s.blocks[0]'hk + (cyclicShift s).sizeUpTo r.1 = s.sizeUpTo (r.1 + 1) := by
        rw [sizeUpTo_eq_sum_take (cyclicShift s) (by rw [cyclicShift_length]; omega),
          sizeUpTo_eq_sum_take s (by omega), cyclicShift_blocks]
        exact head_add_sum_take_rotate s.blocks hk r.2
      dsimp only [θ, φ]; rw [show (finCongr (cyclicShift_length s).symm r).1 = r.1 from rfl,
        ← hadd, Nat.cast_add]; congr 1; ring
    let X := (centerOfBalance s).ofLp 0; let Y := (centerOfBalance s).ofLp 1
    let X' := (centerOfBalance (cyclicShift s)).ofLp 0
    let Y' := (centerOfBalance (cyclicShift s)).ofLp 1
    have hlen_inv : (((cyclicShift s).length : ℝ))⁻¹ = (s.length : ℝ)⁻¹ := by
      rw [cyclicShift_length]
    have hX : X = Real.cos θ * X' + Real.sin θ * Y' := by
      dsimp only [X, Y', X']; simp only [centerOfBalance_ofLp, scaleVertex_apply_zero,
        scaleVertex_apply_one, hlen_inv,
        hcoord Real.sin (fun x ↦ by rw [add_comm]; exact Real.sin_add_two_pi x)]
      change (s.length : ℝ)⁻¹ * ∑ r, Real.sin (θ + φ r) =
        Real.cos θ * ((s.length : ℝ)⁻¹ * ∑ r, Real.sin (φ r)) +
          Real.sin θ * ((s.length : ℝ)⁻¹ * ∑ r, Real.cos (φ r))
      simp only [Real.sin_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hY : Y = Real.cos θ * Y' - Real.sin θ * X' := by
      dsimp only [Y, Y', X']; simp only [centerOfBalance_ofLp, scaleVertex_apply_zero,
        scaleVertex_apply_one, hlen_inv,
        hcoord Real.cos (fun x ↦ by rw [add_comm]; exact Real.cos_add_two_pi x)]
      change (s.length : ℝ)⁻¹ * ∑ r, Real.cos (θ + φ r) =
        Real.cos θ * ((s.length : ℝ)⁻¹ * ∑ r, Real.cos (φ r)) -
          Real.sin θ * ((s.length : ℝ)⁻¹ * ∑ r, Real.sin (φ r))
      simp only [Real.cos_add, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [scaleBalance_def, scaleBalance_def]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_euclidean_two, norm_sq_euclidean_two]; change X' ^ 2 + Y' ^ 2 = X ^ 2 + Y ^ 2
      rw [hX, hY]; linear_combination -(X' ^ 2 + Y' ^ 2) * Real.sin_sq_add_cos_sq θ
/-- A scale `s : Composition n` is balanced when its scalar balance `scaleBalance s` vanishes. -/
def IsBalancedScale {n : ℕ} (s : Composition n) : Prop := scaleBalance s = 0
/-- Unfolding characterization of `IsBalancedScale`. -/
theorem isBalancedScale_iff {n : ℕ} {s : Composition n} :
    IsBalancedScale s ↔ scaleBalance s = 0 := by rfl
/-- `s` is balanced if and only if its vector center of balance vanishes. -/
theorem isBalancedScale_iff_centerOfBalance_eq_zero {n : ℕ} {s : Composition n} :
    IsBalancedScale s ↔ centerOfBalance s = 0 := by
  rw [isBalancedScale_iff, scaleBalance_def, norm_eq_zero]
/-- `IsBalancedScale` is invariant under `cyclicShift`. -/
@[simp] theorem isBalancedScale_cyclicShift_iff {n : ℕ} (s : Composition n) :
    IsBalancedScale (cyclicShift s) ↔ IsBalancedScale s := by
  rw [isBalancedScale_iff, isBalancedScale_iff, scaleBalance_cyclicShift]
private def incHead : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t
private def gaps1 : List Bool → List ℕ
  | [] => [1]
  | true :: bs => 1 :: gaps1 bs
  | false :: bs => incHead (gaps1 bs)
private lemma gaps1_ne_nil : ∀ bs : List Bool, gaps1 bs ≠ []
  | [] => by simp [gaps1]
  | true :: _ => by simp [gaps1]
  | false :: bs => by
    rcases h : gaps1 bs with _ | _
    · exact absurd h (gaps1_ne_nil bs)
    · simp [gaps1, h, incHead]
private lemma gaps1_pos : ∀ (bs : List Bool) {x : ℕ}, x ∈ gaps1 bs → 0 < x
  | [], _, hx => by simp [gaps1] at hx; omega
  | true :: bs, x, hx => by
    simp only [gaps1, List.mem_cons] at hx; exact hx.elim (fun _ ↦ by omega) (gaps1_pos bs)
  | false :: bs, x, hx => by
    rcases h : gaps1 bs with _ | ⟨a, _⟩
    · exact absurd h (gaps1_ne_nil bs)
    · simp only [gaps1, h, incHead, List.mem_cons] at hx
      exact hx.elim (fun _ ↦ by omega) fun hxt ↦ gaps1_pos bs (h ▸ List.mem_cons_of_mem a hxt)
private lemma gaps1_sum : ∀ bs : List Bool, (gaps1 bs).sum = bs.length + 1
  | [] => rfl
  | true :: bs => by simp [gaps1, gaps1_sum bs]; omega
  | false :: bs => by
    have ih := gaps1_sum bs; rcases h : gaps1 bs with _ | ⟨a, _⟩
    · exact absurd h (gaps1_ne_nil bs)
    · rw [h] at ih; simp only [gaps1, h, incHead, List.sum_cons, List.length_cons] at ih ⊢; omega
private def compOfPitchBools {m : ℕ} (p : Fin m → Bool) : Composition (m + 1) :=
  ⟨gaps1 (List.ofFn p), gaps1_pos _, by rw [gaps1_sum, List.length_ofFn]⟩
private lemma nonzeroPartials_gaps1 {M : Type*} [AddCommMonoid M] :
    ∀ (bs : List Bool) (f : ℕ → M),
      ((Finset.range ((gaps1 bs).length - 1)).sum fun r ↦ f (((gaps1 bs).take (r + 1)).sum)) =
        (Finset.range bs.length).sum fun i ↦ if bs[i]? = some true then f (i + 1) else 0
  | [], _ => by simp [gaps1]
  | b :: bs, f => by
    have ih := nonzeroPartials_gaps1 bs (fun x ↦ f (1 + x))
    rcases hg : gaps1 bs with _ | ⟨a, t⟩
    · exact absurd hg (gaps1_ne_nil bs)
    · cases b
      · simp only [gaps1, hg, incHead, List.length_cons, Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_range_succ']
        simp only [List.getElem?_cons_zero, Bool.false_eq_true, Option.some.injEq, ↓reduceIte,
          add_zero, List.getElem?_cons_succ]
        rw [show (∑ r ∈ Finset.range t.length, f ((((a + 1) :: t).take (r + 1)).sum)) =
            ∑ r ∈ Finset.range t.length, f (1 + (((a :: t).take (r + 1)).sum)) from
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [List.take_succ_cons, List.sum_cons]; congr 1; omega, ih]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm 1 (i + 1)]
      · simp only [gaps1, hg, List.length_cons, Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_range_succ' (fun r ↦ f (((1 :: a :: t).take (r + 1)).sum)) t.length,
          Finset.sum_range_succ']
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
          List.getElem?_cons_zero, ↓reduceIte, List.getElem?_cons_succ]
        rw [show (∑ k ∈ Finset.range t.length, f (1 + (a + (t.take k).sum))) =
            ∑ k ∈ Finset.range t.length, f (1 + ((a :: t).take (k + 1)).sum) from
          Finset.sum_congr rfl fun _ _ ↦ by simp [List.take_succ_cons], ih]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm 1 (i + 1)]
private lemma sum_sizeUpTo_compOfPitchBools {M : Type*} [AddCommMonoid M] {m : ℕ}
    (p : Fin m → Bool) (f : ℕ → M) :
    (∑ r : Fin (compOfPitchBools p).length, f ((compOfPitchBools p).sizeUpTo r.1)) =
      f 0 + ∑ i : Fin m, if p i then f (i.1 + 1) else 0 := by
  simp_rw [fun r : Fin (compOfPitchBools p).length ↦ sizeUpTo_eq_sum_take _ r.2.le]
  let l := gaps1 (List.ofFn p); change (∑ r : Fin l.length, f ((l.take r.1).sum)) = _
  have hpos : 0 < l.length := List.length_pos_iff.mpr (gaps1_ne_nil _)
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ f ((l.take r).sum)) l.length]
  rcases Nat.exists_eq_add_of_le' hpos with ⟨d, hd⟩
  rw [hd, Finset.sum_range_succ' (fun r ↦ f ((l.take r).sum)) d, List.take_zero, List.sum_nil,
    add_comm _ (f 0), show d = l.length - 1 by omega, nonzeroPartials_gaps1, List.length_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
private lemma exists_sizeUpTo_compOfPitchBools_iff {m : ℕ} (p : Fin m → Bool) (j : Fin m) :
    (∃ r : Fin (compOfPitchBools p).length, (compOfPitchBools p).sizeUpTo r.1 = j.1 + 1) ↔
      p j = true := by
  have hsum := sum_sizeUpTo_compOfPitchBools p (fun x ↦ if x = j.1 + 1 then (1 : ℕ) else 0)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Nat.succ_ne_zero j.1)), zero_add,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [Fin.val_ne_of_ne hij])
      (fun h ↦ absurd (Finset.mem_univ j) h), ← Finset.card_filter] at hsum
  have hpos : (Finset.univ.filter fun r : Fin (compOfPitchBools p).length ↦
      (compOfPitchBools p).sizeUpTo r.1 = j.1 + 1).card > 0 ↔ p j = true := by
    rw [hsum]; simp only [↓reduceIte]; split_ifs with hp <;> simp [hp]
  simpa [Finset.card_pos, Finset.Nonempty] using hpos
private lemma compOfPitchBools_bijective {m : ℕ} : Function.Bijective (@compOfPitchBools m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p₁ p₂ h ↦ ?_, by rw [composition_card (m + 1), Nat.add_sub_cancel]; simp⟩
  ext j; rw [Bool.eq_iff_iff, ← exists_sizeUpTo_compOfPitchBools_iff p₁ j,
    ← exists_sizeUpTo_compOfPitchBools_iff p₂ j, h]
private lemma int_add_mul_sqrt_three_eq_zero_iff (a b : ℤ) :
    (a : ℝ) + (b : ℝ) * Real.sqrt 3 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hirr : Irrational (Real.sqrt 3) := by simpa using Nat.Prime.irrational_sqrt Nat.prime_three
  by_cases hb : b = 0
  · subst hb; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h; exact ⟨h, rfl⟩
  · let q : ℚ := (-a : ℚ) / (b : ℚ)
    exact absurd (by dsimp only [q]; push_cast; apply eq_of_sub_eq_zero; field_simp
                     have : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb; linarith :
        (q : ℝ) = Real.sqrt 3) (hirr.ne_rat q).symm
private def evenBalancedPred (e : Fin 5 → Bool) : Bool :=
  let p (i : Fin 5) : ℤ := if e i then 1 else 0
  decide (2 * (1 - p 2) + (p 0 + p 4 - p 1 - p 3) = 0 ∧ p 0 + p 1 - p 3 - p 4 = 0)
private def oddBalancedPred (o : Fin 6 → Bool) : Bool :=
  let p (i : Fin 6) : ℤ := if o i then 1 else 0
  decide (p 0 + p 5 - p 2 - p 3 = 0 ∧ 2 * (p 1 - p 4) + (p 0 + p 2 - p 3 - p 5) = 0)
private def evenBalancedFinset : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun e ↦ evenBalancedPred e = true)
private def oddBalancedFinset : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun o ↦ oddBalancedPred o = true)
private def mergeEvenOdd (e : Fin 5 → Bool) (o : Fin 6 → Bool) (i : Fin 11) : Bool :=
  if _ : i.1 % 2 = 0 then o ⟨i.1 / 2, by have := i.2; omega⟩
    else e ⟨i.1 / 2, by have := i.2; omega⟩
private def balanced12Map (eo : (Fin 5 → Bool) × (Fin 6 → Bool)) : Composition 12 :=
  compOfPitchBools (mergeEvenOdd eo.1 eo.2)
private lemma balanced12Map_bijective : Function.Bijective balanced12Map :=
  compOfPitchBools_bijective.comp <| Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ (fun k ↦ p ⟨2 * k.1 + 1, by have := k.2; omega⟩,
        fun k ↦ p ⟨2 * k.1, by have := k.2; omega⟩),
      fun ⟨_, _⟩ ↦ by apply Prod.ext <;> (ext k; fin_cases k <;> rfl),
      fun _ ↦ by ext i; fin_cases i <;> rfl⟩
/-- The finite set of all balanced 12-TET scales (`IsBalancedScale s`), constructed as the
`5 × 10` product of even-pitch and odd-pitch balance solutions. -/
def balancedScales12 : Finset (Composition 12) :=
  (evenBalancedFinset ×ˢ oddBalancedFinset).image balanced12Map
private def sinA : ℕ → ℤ
  | 1 | 5 => 1 | 3 => 2 | 7 | 11 => -1 | 9 => -2 | _ => 0
private def sinB : ℕ → ℤ
  | 2 | 4 => 1 | 8 | 10 => -1 | _ => 0
private def cosA : ℕ → ℤ
  | 0 => 2 | 2 | 10 => 1 | 4 | 8 => -1 | 6 => -2 | _ => 0
private def cosB : ℕ → ℤ
  | 1 | 11 => 1 | 5 | 7 => -1 | _ => 0
private lemma sin_cos_12_table (m : Fin 12) :
    2 * Real.sin (2 * Real.pi * (m.1 : ℝ) / 12) =
      (sinA m.1 : ℝ) + (sinB m.1 : ℝ) * Real.sqrt 3 ∧
    2 * Real.cos (2 * Real.pi * (m.1 : ℝ) / 12) =
      (cosA m.1 : ℝ) + (cosB m.1 : ℝ) * Real.sqrt 3 := by
  have go {k : ℕ} (θ : ℝ) (hθ : 2 * Real.pi * (k : ℝ) / 12 = θ)
      (hs : 2 * Real.sin θ = (sinA k : ℝ) + (sinB k : ℝ) * Real.sqrt 3)
      (hc : 2 * Real.cos θ = (cosA k : ℝ) + (cosB k : ℝ) * Real.sqrt 3) :
      2 * Real.sin (2 * Real.pi * (k : ℝ) / 12) = (sinA k : ℝ) + (sinB k : ℝ) * Real.sqrt 3 ∧
      2 * Real.cos (2 * Real.pi * (k : ℝ) / 12) = (cosA k : ℝ) + (cosB k : ℝ) * Real.sqrt 3 :=
    ⟨hθ ▸ hs, hθ ▸ hc⟩
  rcases m with ⟨k, hk⟩; interval_cases k
  · exact go 0 (by push_cast; ring) (by simp [sinA, sinB]) (by simp [cosA, cosB])
  · exact go (Real.pi / 6) (by push_cast; ring) (by simp [sinA, sinB])
      (by simp [cosA, cosB]; ring)
  · exact go (Real.pi / 3) (by push_cast; ring) (by simp [sinA, sinB]; ring)
      (by simp [cosA, cosB])
  · exact go (Real.pi / 2) (by push_cast; ring) (by simp [sinA, sinB]) (by simp [cosA, cosB])
  · exact go (Real.pi - Real.pi / 3) (by push_cast; ring) (by simp [sinA, sinB]; ring)
      (by simp [cosA, cosB])
  · exact go (Real.pi - Real.pi / 6) (by push_cast; ring) (by simp [sinA, sinB])
      (by simp [cosA, cosB]; ring)
  · exact go Real.pi (by push_cast; ring) (by simp [sinA, sinB]) (by simp [cosA, cosB])
  · exact go (Real.pi / 6 + Real.pi) (by push_cast; ring) (by simp [sinA, sinB])
      (by simp [cosA, cosB]; ring)
  · exact go (Real.pi / 3 + Real.pi) (by push_cast; ring) (by simp [sinA, sinB]; ring)
      (by simp [cosA, cosB])
  · exact go (Real.pi / 2 + Real.pi) (by push_cast; ring) (by simp [sinA, sinB])
      (by simp [cosA, cosB])
  · exact go (2 * Real.pi - Real.pi / 3) (by push_cast; ring) (by simp [sinA, sinB]; ring)
      (by simp [cosA, cosB])
  · exact go (2 * Real.pi - Real.pi / 6) (by push_cast; ring) (by simp [sinA, sinB])
      (by simp [cosA, cosB]; ring)
private lemma sum_pitch_qsqrt3 (p : Fin 11 → Bool) (A B : ℕ → ℤ) :
    ((A 0 : ℝ) + (B 0 : ℝ) * Real.sqrt 3) +
      (∑ i : Fin 11, if p i then (A (i.1 + 1) : ℝ) + (B (i.1 + 1) : ℝ) * Real.sqrt 3 else 0) =
    ((A 0 + ∑ i : Fin 11, if p i then A (i.1 + 1) else 0 : ℤ) : ℝ) +
      ((B 0 + ∑ i : Fin 11, if p i then B (i.1 + 1) else 0 : ℤ) : ℝ) * Real.sqrt 3 := by
  have hite (i : Fin 11) :
      (if p i then (A (i.1 + 1) : ℝ) + (B (i.1 + 1) : ℝ) * Real.sqrt 3 else 0) =
        ((if p i then A (i.1 + 1) else 0 : ℤ) : ℝ) +
          ((if p i then B (i.1 + 1) else 0 : ℤ) : ℝ) * Real.sqrt 3 := by cases p i <;> simp
  simp only [hite, Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_add, Int.cast_sum]; ring
private lemma isBalancedScale_balanced12Map_iff (e : Fin 5 → Bool) (o : Fin 6 → Bool) :
    IsBalancedScale (balanced12Map (e, o)) ↔
      evenBalancedPred e = true ∧ oddBalancedPred o = true := by
  have hsums : ∀ c : Composition 12, IsBalancedScale c ↔
      2 * (∑ r : Fin c.length, Real.sin (2 * Real.pi * (c.sizeUpTo r.1 : ℝ) / 12)) = 0 ∧
      2 * (∑ r : Fin c.length,
        Real.cos (2 * Real.pi * (c.sizeUpTo r.1 : ℝ) / 12)) = 0 := fun c ↦ by
    rw [isBalancedScale_iff_centerOfBalance_eq_zero]
    have hne : ((c.length : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (c.length_pos_iff.mpr (by omega)).ne')
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
      simp only [centerOfBalance_ofLp, scaleVertex_apply_zero, scaleVertex_apply_one,
        WithLp.ofLp_zero, Pi.zero_apply, Nat.cast_ofNat, mul_eq_zero] at hc0 hc1
      exact ⟨by rw [hc0.resolve_left hne, mul_zero], by rw [hc1.resolve_left hne, mul_zero]⟩
    · ext i; fin_cases i
      · change (centerOfBalance c).ofLp 0 = 0
        rw [centerOfBalance_ofLp,
          show (∑ r : Fin c.length, (scaleVertex c r).ofLp 0) = 0 by
            simp only [scaleVertex_apply_zero, Nat.cast_ofNat] at *; linarith,
          mul_zero]
      · change (centerOfBalance c).ofLp 1 = 0
        rw [centerOfBalance_ofLp,
          show (∑ r : Fin c.length, (scaleVertex c r).ofLp 1) = 0 by
            simp only [scaleVertex_apply_one, Nat.cast_ofNat] at *; linarith,
          mul_zero]
  rw [hsums, balanced12Map, Finset.mul_sum, Finset.mul_sum,
    sum_sizeUpTo_compOfPitchBools _ (fun m ↦ 2 * Real.sin (2 * Real.pi * (m : ℝ) / 12)),
    sum_sizeUpTo_compOfPitchBools _ (fun m ↦ 2 * Real.cos (2 * Real.pi * (m : ℝ) / 12))]
  have hs0 := (sin_cos_12_table 0).1; have hc0 := (sin_cos_12_table 0).2
  have hsi : ∀ i : Fin 11, 2 * Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / 12) =
      (sinA (i.1 + 1) : ℝ) + (sinB (i.1 + 1) : ℝ) * Real.sqrt 3 :=
    fun i ↦ by simpa [Fin.val_succ] using (sin_cos_12_table i.succ).1
  have hci : ∀ i : Fin 11, 2 * Real.cos (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / 12) =
      (cosA (i.1 + 1) : ℝ) + (cosB (i.1 + 1) : ℝ) * Real.sqrt 3 :=
    fun i ↦ by simpa [Fin.val_succ] using (sin_cos_12_table i.succ).2
  simp only [Fin.val_zero] at hs0 hc0
  simp only [hs0, hc0, hsi, hci, sum_pitch_qsqrt3, int_add_mul_sqrt_three_eq_zero_iff]
  let bI (b : Bool) : ℤ := if b then 1 else 0
  have hbZ : ∀ (b : Bool) (v : ℤ), (if b = true then v else 0) = bI b * v := by
    rintro (_ | _) _ <;> simp [bI]
  have hs11 (f : ℕ → ℤ) : (∑ i : Fin 11, if mergeEvenOdd e o i then f (i.1 + 1) else 0) =
      bI (o 0) * f 1 + bI (e 0) * f 2 + bI (o 1) * f 3 + bI (e 1) * f 4 + bI (o 2) * f 5 +
      bI (e 2) * f 6 + bI (o 3) * f 7 + bI (e 3) * f 8 + bI (o 4) * f 9 + bI (e 4) * f 10 +
      bI (o 5) * f 11 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hbZ]
    change bI (o 0) * f 1 + (bI (e 0) * f 2 + (bI (o 1) * f 3 + (bI (e 1) * f 4 +
      (bI (o 2) * f 5 + (bI (e 2) * f 6 + (bI (o 3) * f 7 + (bI (e 3) * f 8 +
      (bI (o 4) * f 9 + (bI (e 4) * f 10 + bI (o 5) * f 11))))))))) = _
    ring
  rw [hs11, hs11, hs11, hs11]
  simp only [evenBalancedPred, oddBalancedPred, decide_eq_true_eq, sinA, sinB, cosA, cosB]
  change (0 + _ = 0 ∧ 0 + _ = 0) ∧ (2 + _ = 0 ∧ 0 + _ = 0) ↔
    (2 * (1 - bI (e 2)) + (bI (e 0) + bI (e 4) - bI (e 1) - bI (e 3)) = 0 ∧
      bI (e 0) + bI (e 1) - bI (e 3) - bI (e 4) = 0) ∧
    (bI (o 0) + bI (o 5) - bI (o 2) - bI (o 3) = 0 ∧
      2 * (bI (o 1) - bI (o 4)) + (bI (o 0) + bI (o 2) - bI (o 3) - bI (o 5)) = 0)
  omega
/-- Membership in `balancedScales12` characterizes `IsBalancedScale` on `Composition 12`. -/
theorem mem_balancedScales12_iff (s : Composition 12) :
    s ∈ balancedScales12 ↔ IsBalancedScale s := by
  rcases balanced12Map_bijective.surjective s with ⟨⟨e, o⟩, rfl⟩
  simp only [balancedScales12, Finset.mem_image, Finset.mem_product, evenBalancedFinset,
    oddBalancedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    isBalancedScale_balanced12Map_iff]
  exact ⟨fun ⟨⟨_, _⟩, hpred, heq⟩ ↦ by
      rcases Prod.mk.inj (balanced12Map_bijective.injective heq) with ⟨rfl, rfl⟩; exact hpred,
    fun hpred ↦ ⟨(e, o), hpred, rfl⟩⟩
/-- There are `50` balanced scales in `Composition 12`. -/
theorem card_balancedScales12 : balancedScales12.card = 50 := by
  rw [balancedScales12, Finset.card_image_of_injective _ balanced12Map_bijective.injective,
    Finset.card_product, show evenBalancedFinset.card = 5 by decide,
    show oddBalancedFinset.card = 10 by decide]
/-- The `50` balanced scales in `Composition 12` partition into `18` mode classes. -/
theorem transversalDim_balancedScales12 : transversalDim balancedScales12 = 18 := by
  rw [transversalDim_eq_card_image_blockOrbit, balancedScales12, Finset.image_image]; decide

/-! ### Sections 3.3.4 & Example 6: Single-mode scales, Burnside formula, and length-6 orbits -/

private lemma rotate_period_iff_flatten {l : List ℕ} {d q : ℕ} (hd : 0 < d)
    (hlen : l.length = d * q) :
    l.rotate d = l ↔ l = (List.replicate q (l.take d)).flatten := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen); subst hnil; simp
  have hdle : d ≤ l.length := by nlinarith
  have htake : (l.take d).length = d := List.length_take_of_le hdle
  refine ⟨fun hrot ↦ ?_, fun hflat ↦ ?_⟩
  · have hmod : ∀ i (hi : i < l.length),
        l[i]'hi = l[i % d]'(lt_of_lt_of_le (Nat.mod_lt i hd) hdle) :=
      fun i ↦ Nat.strongRecOn i fun i ih hi ↦ by
        by_cases hid : i < d
        · simp [Nat.mod_eq_of_lt hid]
        · have h1 : (l.rotate d)[i - d]'(by simp; omega) = l[i]'hi := by
            simp [List.getElem_rotate, Nat.sub_add_cancel (by omega : d ≤ i), Nat.mod_eq_of_lt hi]
          have h2 : (l.rotate d)[i - d]'(by simp; omega) = l[i - d]'(by omega) := by simp [hrot]
          rw [← h1, h2, ih (i - d) (by omega) (by omega)]
          have hmeq : (i - d) % d = i % d := by
            conv_rhs => rw [show i = (i - d) + d by omega]; rw [Nat.add_mod_right]
          simp [hmeq]
    have hfl : (List.replicate q (l.take d)).flatten.length = l.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate, htake, hlen, mul_comm]
    have hget : ∀ (m i : ℕ) (hi' : i < (List.replicate m (l.take d)).flatten.length),
        (List.replicate m (l.take d)).flatten[i]'hi' =
          (l.take d)[i % d]'(by rw [htake]; exact Nat.mod_lt i hd) := fun m ↦ by
      induction m with
      | zero => intro i hi'; simp at hi'
      | succ m ih =>
        intro i hi'; simp only [List.replicate_succ, List.flatten_cons] at hi' ⊢
        by_cases hid : i < d
        · rw [List.getElem_append_left (by omega)]; simp [Nat.mod_eq_of_lt hid]
        · rw [List.getElem_append_right (by omega)]
          have hi'' : i - d < (List.replicate m (l.take d)).flatten.length := by
            simp only [List.length_append, htake] at hi'; omega
          have heq : (List.replicate m (l.take d)).flatten[i - (l.take d).length]'(by
              simp only [List.length_append] at hi'; omega) =
              (List.replicate m (l.take d)).flatten[i - d]'hi'' := by simp [htake]
          rw [heq, ih (i - d) hi'']
          have hmeq : (i - d) % d = i % d := by
            conv_rhs => rw [show i = (i - d) + d by omega]; rw [Nat.add_mod_right]
          simp [hmeq]
    exact List.ext_getElem hfl.symm fun i hi _ ↦ by
      rw [hget q i (hfl.symm ▸ hi), List.getElem_take, hmod i hi]
  · rw [hflat]; rcases Nat.exists_eq_add_of_le' hq with ⟨q', rfl⟩
    rw [List.replicate_succ, List.flatten_cons]
    calc (l.take d ++ (List.replicate q' (l.take d)).flatten).rotate d
        = (l.take d ++ (List.replicate q' (l.take d)).flatten).rotate (l.take d).length := by
          rw [htake]
      _ = (List.replicate q' (l.take d)).flatten ++ l.take d := List.rotate_append_length_eq _ _
      _ = (List.replicate (q' + 1) (l.take d)).flatten := by
          rw [show (List.replicate q' (l.take d)).flatten ++ l.take d =
            (List.replicate q' (l.take d) ++ [l.take d]).flatten by simp, ← List.replicate_succ']
      _ = l.take d ++ (List.replicate q' (l.take d)).flatten := by
          rw [List.replicate_succ, List.flatten_cons]
/-- For `1 ≤ n`, a scale has a singleton mode orbit iff it is fixed by `cyclicShift`. -/
theorem card_modeOrbit_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    (modeOrbit s).card = 1 ↔ cyclicShift s = s := by
  rw [card_modeOrbit_eq_minimalPeriod hn s, Function.minimalPeriod_eq_one_iff_isFixedPt,
    Function.IsFixedPt]
/-- The six 12-TET scales with a single mode (`(12)`, `(6,6)`, `(4,4,4)`, `(3,3,3,3)`,
`(2,2,2,2,2,2)`, and `(1,...,1)`). -/
def singleModeScales12 : Finset (Composition 12) :=
  {Composition.single 12 (by omega), ⟨[6, 6], by decide, by decide⟩,
    ⟨[4, 4, 4], by decide, by decide⟩, ⟨[3, 3, 3, 3], by decide, by decide⟩,
    hexatonicScale, Composition.ones 12}
/-- A 12-TET scale has a single mode if and only if it belongs to `singleModeScales12`. -/
theorem card_modeOrbit_eq_one_12_iff (s : Composition 12) :
    (modeOrbit s).card = 1 ↔ s ∈ singleModeScales12 := by
  rw [card_modeOrbit_eq_one_iff (by omega)]; refine ⟨fun hfix ↦ ?_, fun hmem ↦ ?_⟩
  · have hpos : 0 < s.blocks.length := s.length_pos_iff.mpr (by omega)
    have hrot : s.blocks.rotate 1 = s.blocks := by
      simpa [cyclicShift_blocks] using congrArg Composition.blocks hfix
    have hfl := (rotate_period_iff_flatten Nat.one_pos (one_mul s.blocks.length).symm).mp hrot
    have h1 : s.blocks.take 1 = [s.blocks[0]'hpos] :=
      List.ext_getElem (by simp; omega) fun i hi _ ↦ by
        obtain rfl : i = 0 := by simp at hi; omega
        simp
    have hflat_single (m x : ℕ) : (List.replicate m [x]).flatten = List.replicate m x := by
      induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]
    obtain ⟨k, a, hrep⟩ : ∃ k a, s.blocks = List.replicate k a :=
      ⟨s.blocks.length, s.blocks[0]'hpos, by rw [h1, hflat_single] at hfl; exact hfl⟩
    have hsum : k * a = 12 := by
      have := congrArg List.sum hrep; simpa [s.blocks_sum] using this.symm
    have hkl : k ≤ 12 := by simpa [Composition.length, hrep] using s.length_le
    have hkpos : 0 < k := by simpa [hrep] using hpos
    have hdiv : (k = 1 ∧ a = 12) ∨ (k = 2 ∧ a = 6) ∨ (k = 3 ∧ a = 4) ∨
        (k = 4 ∧ a = 3) ∨ (k = 6 ∧ a = 2) ∨ (k = 12 ∧ a = 1) := by
      have : a ≤ 12 := by nlinarith
      interval_cases k <;> omega
    simp only [singleModeScales12, Finset.mem_insert, Finset.mem_singleton]
    rcases hdiv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Composition.ext (by rw [hrep, Composition.single_blocks]; rfl))
    · exact Or.inr (Or.inl (Composition.ext hrep))
    · exact Or.inr (Or.inr (Or.inl (Composition.ext hrep)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Composition.ext hrep))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Composition.ext hrep)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Composition.ext (by rw [hrep, Composition.ones_blocks]))))))
  · simp only [singleModeScales12, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> apply Composition.ext <;>
      simp [cyclicShift_blocks, Composition.single_blocks, Composition.ones_blocks, hexatonicScale]
/-- There are `6` single-mode scales in `Composition 12`. -/
theorem card_singleModeScales12 : singleModeScales12.card = 6 := by
  rw [← Finset.card_image_of_injective _ blocks_injective]; decide
/-- The monotonic single-pitch scale `(12)` is not balanced. -/
theorem not_isBalancedScale_single_12 :
    ¬ IsBalancedScale (Composition.single 12 (by omega)) := by
  rw [← mem_balancedScales12_iff]; intro hmem
  have hblk := Finset.mem_image_of_mem Composition.blocks hmem
  rw [balancedScales12, Finset.image_image] at hblk; exact absurd hblk (by decide)
/-- Every single-mode scale in 12-TET other than `(12)` is balanced (`∈ balancedScales12`). -/
theorem mem_balancedScales12_of_mem_singleModeScales12 {s : Composition 12}
    (hs : s ∈ singleModeScales12) (hne : s ≠ Composition.single 12 (by omega)) :
    s ∈ balancedScales12 := by
  suffices hblk : s.blocks ∈ balancedScales12.image Composition.blocks by
    rcases Finset.mem_image.mp hblk with ⟨t, ht, hst⟩; exact blocks_injective hst ▸ ht
  rw [balancedScales12, Finset.image_image]
  simp only [singleModeScales12, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals decide
private lemma card_fixed_cyclicShift_pred (P : ℕ → Prop) [DecidablePred P]
    {n k r : ℕ} (hk : 1 ≤ k) :
    (((compositionsOfLength n k).filter fun s ↦ ∀ b ∈ s.blocks, P b).filter
      fun s ↦ (cyclicShift^[r]) s = s).card =
      if (k / Nat.gcd k r) ∣ n then
        ((compositionsOfLength (n / (k / Nat.gcd k r)) (Nat.gcd k r)).filter
          fun s ↦ ∀ b ∈ s.blocks, P b).card
      else 0 := by
  let d := Nat.gcd k r; let q := k / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hk
  have hkq : d * q = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k r)
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos; · rw [h0, mul_zero] at hkq; omega
    · exact hpos
  have hflat_of_mem : ∀ {N : ℕ} (s : Composition N),
      s ∈ ((compositionsOfLength N k).filter fun s ↦ ∀ b ∈ s.blocks, P b).filter
        (fun s ↦ (cyclicShift^[r]) s = s) →
      s.blocks = (List.replicate q (s.blocks.take d)).flatten := fun s hs ↦ by
    have hmem := Finset.mem_filter.mp hs
    have hlen : s.blocks.length = k := mem_compositionsOfLength.mp (Finset.mem_filter.mp hmem.1).1
    have hper : Function.IsPeriodicPt cyclicShift k s := hlen ▸ iterate_length_cyclicShift s
    have hd_fix : (cyclicShift^[d]) s = s := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (Nat.dvd_gcd hper.minimalPeriod_dvd (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hmem.2))
    have hrot : s.blocks.rotate d = s.blocks := by
      simpa [iterate_cyclicShift_blocks] using congrArg Composition.blocks hd_fix
    exact (rotate_period_iff_flatten hd_pos (hlen.trans hkq.symm)).mp hrot
  split_ifs with hqn
  · rcases hqn with ⟨m, hm⟩; rw [show n / q = m by rw [hm, Nat.mul_div_cancel_left m hq_pos]]
    refine Finset.card_bij (fun s hs ↦
      ({ blocks := s.blocks.take d, blocks_pos := fun hx ↦ s.blocks_pos (List.mem_of_mem_take hx)
         blocks_sum := by
           have hsum := congrArg List.sum (hflat_of_mem s hs)
           simp only [s.blocks_sum, List.sum_flatten, List.map_replicate, List.sum_replicate,
             smul_eq_mul] at hsum
           exact Nat.eq_of_mul_eq_mul_left hq_pos (hm.symm.trans hsum).symm } : Composition m))
      (fun s hs ↦ by
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
        have hlen := mem_compositionsOfLength.mp h1.1
        simp only [Finset.mem_filter, mem_compositionsOfLength]
        exact ⟨List.length_take_of_le (by nlinarith), fun b hb ↦ h1.2 b (List.mem_of_mem_take hb)⟩)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ Composition.ext <| by
        have htk : s₁.blocks.take d = s₂.blocks.take d := congrArg Composition.blocks heq
        rw [hflat_of_mem s₁ hs₁, hflat_of_mem s₂ hs₂, htk])
      fun u hu ↦ ?_
    have hu' := Finset.mem_filter.mp hu
    have hulen : u.blocks.length = d := mem_compositionsOfLength.mp hu'.1
    let s : Composition n := ⟨(List.replicate q u.blocks).flatten, fun hx ↦ by
        rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
        exact u.blocks_pos ((List.mem_replicate.mp hl).2 ▸ hxl),
      by simp only [List.sum_flatten, List.map_replicate, Composition.blocks_sum,
           List.sum_replicate, smul_eq_mul]; exact hm.symm⟩
    have hslen : s.blocks.length = d * q := by
      simp [s, List.length_flatten, List.map_replicate, hulen, mul_comm]
    have hstake : s.blocks.take d = u.blocks := by
      rcases Nat.exists_eq_add_of_le' hq_pos with ⟨q', hq'⟩
      change (List.replicate q u.blocks).flatten.take d = u.blocks
      rw [hq', List.replicate_succ, List.flatten_cons,
        List.take_append_of_le_length hulen.symm.le, List.take_of_length_le hulen.le]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_compositionsOfLength.mpr
      (hslen.trans hkq), fun b hb ↦ ?_⟩, ?_⟩, Composition.ext hstake⟩
    · rcases List.mem_flatten.mp hb with ⟨l, hl, hbl⟩
      exact hu'.2 b ((List.mem_replicate.mp hl).2 ▸ hbl)
    · have hd_fix : Function.IsPeriodicPt cyclicShift d s := Composition.ext <| by
        rw [iterate_cyclicShift_blocks]
        exact (rotate_period_iff_flatten hd_pos hslen).mpr (by rw [hstake])
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
        (hd_fix.minimalPeriod_dvd.trans (Nat.gcd_dvd_right k r))
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
    have hsum := congrArg List.sum (hflat_of_mem s hs)
    simp only [s.blocks_sum, List.sum_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul] at hsum
    exact hqn ⟨(s.blocks.take d).sum, hsum⟩
private lemma mem_of_mem_modeOrbit_of_inv {n : ℕ} {A : Finset (Composition n)}
    (hinv : ∀ s ∈ A, cyclicShift s ∈ A) {s t : Composition n}
    (hs : s ∈ A) (ht : t ∈ modeOrbit s) : t ∈ A := by
  rcases mem_modeOrbit_iff_exists_nat.mp ht with ⟨m, rfl⟩; clear ht
  induction m with
  | zero => exact hs
  | succ _ ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
private lemma burnside_invariant_length {n k : ℕ} (hn : 1 ≤ n)
    (A : Finset (Composition n)) (hlen : ∀ s ∈ A, s.length = k)
    (hinv : ∀ s ∈ A, cyclicShift s ∈ A) :
    k * transversalDim A =
      ∑ r ∈ Finset.range k, (A.filter fun s ↦ (cyclicShift^[r]) s = s).card := by
  have hfiber : ∀ s ∈ A,
      ((Finset.range k).filter fun r ↦ (cyclicShift^[r]) s = s).card =
        k / (modeOrbit s).card := by
    intro s hs; have hp_eq := card_modeOrbit_eq_minimalPeriod hn s
    have hp_dvd : (modeOrbit s).card ∣ k := hlen s hs ▸ card_modeOrbit_dvd_length hn s
    have hp_pos : 0 < (modeOrbit s).card := Finset.card_pos.mpr ⟨s, self_mem_modeOrbit s⟩
    rw [← Finset.card_range (k / (modeOrbit s).card)]
    refine Finset.card_bij (fun r _ ↦ r / (modeOrbit s).card)
      (fun r hr ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hr
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
          (by rw [mul_comm, Nat.div_mul_cancel hp_dvd]; exact hr.1)))
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        rw [Finset.mem_filter] at hr₁ hr₂
        have hd1 : (modeOrbit s).card ∣ r₁ :=
          hp_eq ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hr₁.2
        have hd2 : (modeOrbit s).card ∣ r₂ :=
          hp_eq ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hr₂.2
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])
      fun j hj ↦ ⟨(modeOrbit s).card * j, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hp_pos)
          (Nat.mul_div_cancel' hp_dvd).le),
          Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (hp_eq ▸ dvd_mul_right _ _)⟩,
        Nat.mul_div_cancel_left j hp_pos⟩
  rw [show (∑ r ∈ Finset.range k, (A.filter fun s ↦ (cyclicShift^[r]) s = s).card) =
        ∑ s ∈ A, ((Finset.range k).filter fun r ↦ (cyclicShift^[r]) s = s).card by
      simp only [Finset.card_filter]; exact Finset.sum_comm,
    Finset.sum_congr rfl hfiber,
    ← Finset.sum_fiberwise_of_maps_to (g := modeOrbit) (t := A.image modeOrbit)
      (fun _ hs ↦ Finset.mem_image_of_mem modeOrbit hs),
    transversalDim_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  rcases Finset.mem_image.mp hO with ⟨s₀, hs₀, rfl⟩
  rw [show A.filter (fun s ↦ modeOrbit s = modeOrbit s₀) = modeOrbit s₀ by
      ext s; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, heq⟩ ↦ heq ▸ self_mem_modeOrbit s,
        fun hm ↦ ⟨mem_of_mem_modeOrbit_of_inv hinv hs₀ hm, modeOrbit_eq_of_mem hm⟩⟩,
    Finset.sum_congr rfl (fun _ hs ↦ by rw [modeOrbit_eq_of_mem hs]), Finset.sum_const,
    smul_eq_mul, Nat.mul_div_cancel' (hlen s₀ hs₀ ▸ card_modeOrbit_dvd_length hn s₀)]
private lemma card_fixed_compositionsOfLength {n k r : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    ((compositionsOfLength n k).filter fun s ↦ (cyclicShift^[r]) s = s).card =
      if (k / Nat.gcd k r) ∣ n then
        (n / (k / Nat.gcd k r) - 1).choose (Nat.gcd k r - 1)
      else 0 := by
  have h := card_fixed_cyclicShift_pred (fun _ ↦ True) (n := n) (k := k) (r := r) hk1
  have htr : ∀ {m l : ℕ},
      ((compositionsOfLength m l).filter fun s ↦ ∀ b ∈ s.blocks, True) =
        compositionsOfLength m l := fun {_ _} ↦ by ext s; simp
  rw [htr] at h; rw [h]; split_ifs with hdvd
  · rw [htr]; have hd_pos : 0 < Nat.gcd k r := Nat.gcd_pos_of_pos_left r hk1
    have hkq : Nat.gcd k r * (k / Nat.gcd k r) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k r)
    have hq_pos : 0 < k / Nat.gcd k r := by
      rcases Nat.eq_zero_or_pos (k / Nat.gcd k r) with h0 | hpos
      · rw [h0, mul_zero] at hkq; omega
      · exact hpos
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos; · simp at hm; omega
      · exact hpos
    rw [hm, Nat.mul_div_cancel_left m hq_pos]
    exact card_compositionsOfLength hm_pos hd_pos (by nlinarith)
  · rfl
/-- Burnside orbit-counting formula for `compositionsOfLength n k` (`1 ≤ k ≤ n`). -/
theorem mul_transversalDim_compositionsOfLength {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    k * transversalDim (compositionsOfLength n k) =
      ∑ r ∈ Finset.range k,
        if (k / Nat.gcd k r) ∣ n then
          (n / (k / Nat.gcd k r) - 1).choose (Nat.gcd k r - 1)
        else 0 := by
  rw [burnside_invariant_length hn _ (fun _ h ↦ mem_compositionsOfLength.mp h)
    (fun s hs ↦ by rw [mem_compositionsOfLength, cyclicShift_length]
                   exact mem_compositionsOfLength.mp hs)]
  exact Finset.sum_congr rfl fun _ _ ↦ card_fixed_compositionsOfLength hn hk1 hkn
/-- Transversal dimension of any subset `A ⊆ Composition n` (`1 ≤ n`) decomposes as the sum
over lengths `1 ≤ k ≤ n`. -/
theorem transversalDim_eq_sum_sliceByLength {n : ℕ} (hn : 1 ≤ n) (A : Finset (Composition n)) :
    transversalDim A = ∑ k ∈ Finset.Icc 1 n, transversalDim (sliceByLength A k) := by
  simp only [transversalDim_def]; rw [← Finset.card_biUnion]
  · congr 1; ext O; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc,
      mem_sliceByLength]
    exact ⟨fun ⟨s, hs, hO⟩ ↦ ⟨s.length, ⟨s.length_pos_iff.mpr (by omega), s.length_le⟩,
        s, ⟨hs, rfl⟩, hO⟩, fun ⟨_, _, s, ⟨hs, _⟩, hO⟩ ↦ ⟨s, hs, hO⟩⟩
  · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro O h1 h2
    rcases Finset.mem_image.mp h1 with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s₂, hs₂, heq⟩
    exact hne ((mem_sliceByLength.mp hs₁).2.symm.trans
      ((length_eq_of_mem_modeOrbit (heq ▸ self_mem_modeOrbit s₁)).trans
        (mem_sliceByLength.mp hs₂).2))
/-- There are `66` pentatonic mode classes (`k = 5`) in 12-TET. -/
theorem transversalDim_compositionsOfLength_12_5 :
    transversalDim (compositionsOfLength 12 5) = 66 := by
  have := mul_transversalDim_compositionsOfLength (n := 12) (k := 5) (by omega) (by omega)
    (by omega)
  have : (∑ r ∈ Finset.range 5, if (5 / Nat.gcd 5 r) ∣ 12 then
      (12 / (5 / Nat.gcd 5 r) - 1).choose (Nat.gcd 5 r - 1) else 0) = 330 := by decide
  omega
/-- There are `80` hexatonic mode classes (`k = 6`) in 12-TET. -/
theorem transversalDim_compositionsOfLength_12_6 :
    transversalDim (compositionsOfLength 12 6) = 80 := by
  have := mul_transversalDim_compositionsOfLength (n := 12) (k := 6) (by omega) (by omega)
    (by omega)
  have : (∑ r ∈ Finset.range 6, if (6 / Nat.gcd 6 r) ∣ 12 then
      (12 / (6 / Nat.gcd 6 r) - 1).choose (Nat.gcd 6 r - 1) else 0) = 480 := by decide
  omega
/-- There are `66` heptatonic mode classes (`k = 7`) in 12-TET. -/
theorem transversalDim_compositionsOfLength_12_7 :
    transversalDim (compositionsOfLength 12 7) = 66 := by
  have := mul_transversalDim_compositionsOfLength (n := 12) (k := 7) (by omega) (by omega)
    (by omega)
  have : (∑ r ∈ Finset.range 7, if (7 / Nat.gcd 7 r) ∣ 12 then
      (12 / (7 / Nat.gcd 7 r) - 1).choose (Nat.gcd 7 r - 1) else 0) = 462 := by decide
  omega
/-- There are `351` mode classes of scales in 12-TET. -/
theorem transversalDim_univ_12 :
    transversalDim (Finset.univ : Finset (Composition 12)) = 351 := by
  rw [transversalDim_eq_sum_sliceByLength (by omega)]
  have hslice : ∀ k ∈ Finset.Icc 1 12,
      transversalDim (sliceByLength (Finset.univ : Finset (Composition 12)) k) =
        (∑ r ∈ Finset.range k, if (k / Nat.gcd k r) ∣ 12 then
          (12 / (k / Nat.gcd k r) - 1).choose (Nat.gcd k r - 1) else 0) / k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [show sliceByLength (Finset.univ : Finset (Composition 12)) k = compositionsOfLength 12 k
        by ext s; simp,
      ← mul_transversalDim_compositionsOfLength (n := 12) (k := k) (by omega) hk.1 hk.2,
      Nat.mul_div_cancel_left _ hk.1]
  rw [Finset.sum_congr rfl hslice]; decide
/-- There are `462` scales of length `6` in 12-TET. -/
theorem card_compositionsOfLength_12_6 : (compositionsOfLength 12 6).card = 462 := by
  rw [card_compositionsOfLength (by omega) (by omega) (by omega)]; decide
/-- Among the `462` length-`6` scales in 12-TET, there is `1` scale with `1` mode, `2` scales
with `2` modes, `9` scales with `3` modes, `12` scales with `< 6` modes, and `450` scales with
`6` modes. -/
theorem card_length_6_orbit_decomposition_12 :
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 1).card = 1 ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 2).card = 2 ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 3).card = 9 ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card < 6).card = 12 ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 6).card = 450 := by
  let C := compositionsOfLength 12 6
  let S (d : ℕ) := C.filter fun s ↦ (modeOrbit s).card = d
  let Slt6 := C.filter fun s ↦ (modeOrbit s).card < 6
  let F (r : ℕ) := C.filter fun s ↦ (cyclicShift^[r]) s = s
  have hF1 : (F 1).card = 1 := by
    rw [card_fixed_compositionsOfLength (by omega) (by omega) (by omega)]; decide
  have hF2 : (F 2).card = 3 := by
    rw [card_fixed_compositionsOfLength (by omega) (by omega) (by omega)]; decide
  have hF3 : (F 3).card = 10 := by
    rw [card_fixed_compositionsOfLength (by omega) (by omega) (by omega)]; decide
  have hmemF : ∀ r s, s ∈ C → (s ∈ F r ↔ (modeOrbit s).card ∣ r) := fun r s hs ↦ by
    simp only [F, Finset.mem_filter, hs, true_and, card_modeOrbit_eq_minimalPeriod (by omega) s]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  have hdiv6 : ∀ s ∈ C, (modeOrbit s).card = 1 ∨ (modeOrbit s).card = 2 ∨
      (modeOrbit s).card = 3 ∨ (modeOrbit s).card = 6 := fun s hs ↦ by
    have hpos : 0 < (modeOrbit s).card := Finset.card_pos.mpr ⟨s, self_mem_modeOrbit s⟩
    have hd6 : (modeOrbit s).card ∣ 6 :=
      mem_compositionsOfLength.mp hs ▸ card_modeOrbit_dvd_length (by omega) s
    have hle := Nat.le_of_dvd (by omega) hd6; interval_cases (modeOrbit s).card <;> omega
  have hS1 : S 1 = F 1 := by
    ext s; simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨hs, h1⟩ ↦ (hmemF 1 s hs).mpr (by rw [h1]),
      fun hf ↦ ⟨(Finset.mem_filter.mp hf).1,
        Nat.dvd_one.mp ((hmemF 1 s (Finset.mem_filter.mp hf).1).mp hf)⟩⟩
  have hS12 : S 1 ∪ S 2 = F 2 := by
    ext s; simp only [S, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
    · rcases h with ⟨hs, h1⟩ | ⟨hs, h2⟩
      · exact (hmemF 2 s hs).mpr (by rw [h1]; decide)
      · exact (hmemF 2 s hs).mpr (by rw [h2])
    · have hs := (Finset.mem_filter.mp hf).1; have hd := (hmemF 2 s hs).mp hf
      simp only [hs, true_and]
      rcases hdiv6 s hs with h | h | h | h <;> rw [h] at hd ⊢ <;> (revert hd; decide)
  have hS13 : S 1 ∪ S 3 = F 3 := by
    ext s; simp only [S, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
    · rcases h with ⟨hs, h1⟩ | ⟨hs, h3⟩
      · exact (hmemF 3 s hs).mpr (by rw [h1]; decide)
      · exact (hmemF 3 s hs).mpr (by rw [h3])
    · have hs := (Finset.mem_filter.mp hf).1; have hd := (hmemF 3 s hs).mp hf
      simp only [hs, true_and]
      rcases hdiv6 s hs with h | h | h | h <;> rw [h] at hd ⊢ <;> (revert hd; decide)
  have hSlt : Slt6 = (S 1 ∪ S 2) ∪ S 3 := by
    ext s; simp only [Slt6, S, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hs, hlt⟩ ↦ ?_,
      fun h ↦ by rcases h with (⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩ <;> exact ⟨hs, by omega⟩⟩
    simp only [hs, true_and]; rcases hdiv6 s hs with h | h | h | h <;> rw [h] at hlt ⊢ <;> omega
  have hS6 : S 6 = C.filter (fun s ↦ ¬ (modeOrbit s).card < 6) := by
    ext s; simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨hs, h6⟩ ↦ ⟨hs, by omega⟩,
      fun ⟨hs, hge⟩ ↦ ⟨hs, by rcases hdiv6 s hs with h | h | h | h <;> omega⟩⟩
  have hd12 : Disjoint (S 1) (S 2) := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd13 : Disjoint (S 1) (S 3) := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
  have hd123 : Disjoint (S 1 ∪ S 2) (S 3) := Finset.disjoint_left.mpr fun s h12 h3 ↦ by
    simp only [S, Finset.mem_union, Finset.mem_filter] at h12 h3; omega
  have hc1 : (S 1).card = 1 := hS1 ▸ hF1
  have hc12 : (S 1).card + (S 2).card = 3 := by
    rw [← Finset.card_union_of_disjoint hd12, hS12, hF2]
  have hc13 : (S 1).card + (S 3).card = 10 := by
    rw [← Finset.card_union_of_disjoint hd13, hS13, hF3]
  have hclt : Slt6.card = (S 1).card + (S 2).card + (S 3).card := by
    rw [hSlt, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hcall : Slt6.card + (S 6).card = 462 := by
    rw [hS6]; exact (Finset.card_filter_add_card_filter_not _).trans card_compositionsOfLength_12_6
  exact ⟨hc1, show (S 2).card = 2 by omega, show (S 3).card = 9 by omega,
    show Slt6.card = 12 by omega, show (S 6).card = 450 by omega⟩

/-! ### Section 3.6.5 & Example 8: First Symbol Rule and Thue-Morse 12-TET scales -/

/-- Scale in `Composition n` induced by a word factor `w : Fin n → α` (`1 ≤ n`) under the
First Symbol Rule. -/
def firstSymbolRuleFactor {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → α) : Composition n :=
  ⟨gaps1 (List.ofFn fun i : Fin (n - 1) ↦ decide (w ⟨i.1 + 1, by omega⟩ = w ⟨0, hn⟩)),
    gaps1_pos _, by rw [gaps1_sum, List.length_ofFn]; omega⟩
/-- A position `k : Fin n` appears as a block boundary `sizeUpTo r` of `firstSymbolRuleFactor hn w`
if and only if `w k = w ⟨0, hn⟩`. -/
theorem exists_sizeUpTo_firstSymbolRuleFactor_iff {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → α) (k : Fin n) :
    (∃ r : Fin (firstSymbolRuleFactor hn w).length,
      (firstSymbolRuleFactor hn w).sizeUpTo r.1 = k.1) ↔ w k = w ⟨0, hn⟩ := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  let p : Fin m → Bool := fun i ↦ decide (w ⟨i.1 + 1, by omega⟩ = w ⟨0, hn⟩)
  rw [show firstSymbolRuleFactor hn w = compOfPitchBools p from
    Composition.ext (by simp [firstSymbolRuleFactor, compOfPitchBools, p])]
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [show k = ⟨0, hn⟩ from Fin.ext hk0]; simp only [iff_true]
    exact ⟨⟨0, (compOfPitchBools p).length_pos_iff.mpr (by omega)⟩, Composition.sizeUpTo_zero _⟩
  · let j : Fin m := ⟨k.1 - 1, by have := k.2; omega⟩
    rw [show k = ⟨j.1 + 1, by omega⟩ from Fin.ext (by simp [j]; omega)]
    exact (exists_sizeUpTo_compOfPitchBools_iff p j).trans decide_eq_true_iff
/-- If no later entry of `w` matches `w 0`, the First Symbol Rule produces `(n)`. -/
theorem firstSymbolRuleFactor_eq_single_of_forall_ne {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → α) (hne : ∀ i : Fin n, 0 < i.1 → w i ≠ w ⟨0, hn⟩) :
    firstSymbolRuleFactor hn w = Composition.single n (by omega) := by
  have hall (m : ℕ) : gaps1 (List.replicate m false) = [m + 1] := by
    induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, gaps1, incHead, ih]
  apply Composition.ext; change gaps1 _ = [n]
  rw [show (List.ofFn fun i : Fin (n - 1) ↦ decide (w ⟨i.1 + 1, by omega⟩ = w ⟨0, hn⟩)) =
      List.replicate (n - 1) false from
    List.ext_getElem (by simp) fun i hi _ ↦ by
      have : i < n - 1 := by simpa using hi
      simp [hne ⟨i + 1, by omega⟩ (Nat.succ_pos i)], hall, Nat.sub_add_cancel hn]
private lemma firstSymbolRuleFactor_comp_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → α) {f : α → β} (hf : Function.Injective f) :
    firstSymbolRuleFactor hn (fun i ↦ f (w i)) = firstSymbolRuleFactor hn w :=
  Composition.ext <| congrArg gaps1 <| List.ext_getElem (by simp) fun _ _ _ ↦ by simp [hf.eq_iff]
/-- Set of scales in `Composition n` induced by all length-`n` factors of `w : Fin N → α`
under the First Symbol Rule. -/
def firstSymbolRuleScales {α : Type*} [DecidableEq α] {n N : ℕ} (hn : 1 ≤ n)
    (w : Fin N → α) : Finset (Composition n) :=
  Finset.univ.image fun k₀ : Fin (N + 1 - n) ↦
    firstSymbolRuleFactor hn (fun i : Fin n ↦ w ⟨k₀.1 + i.1, by have := k₀.2; have := i.2; omega⟩)
private lemma thueMorse_two_pow_mul_add : ∀ (k q r : ℕ), r < 2 ^ k →
    TauCeti.thueMorse (2 ^ k * q + r) = xor (TauCeti.thueMorse q) (TauCeti.thueMorse r)
  | 0, q, r, hr => by
      obtain rfl : r = 0 := by omega
      simp [TauCeti.thueMorse_zero]
  | k + 1, q, r, hr => by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hq : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q + r / 2) + r % 2 := by
        have := Nat.div_add_mod r 2; ring_nf at *; omega
      rw [hq]
      rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
      · have hq0 : 2 * (2 ^ k * q + r / 2) + r % 2 = 2 * (2 ^ k * q + r / 2) := by omega
        have hr0' : r = 2 * (r / 2) := by omega
        rw [hq0, TauCeti.thueMorse_two_mul, thueMorse_two_pow_mul_add k q (r / 2) (by omega)]
        conv_rhs => rw [hr0', TauCeti.thueMorse_two_mul]
      · have hq1 : 2 * (2 ^ k * q + r / 2) + r % 2 = 2 * (2 ^ k * q + r / 2) + 1 := by omega
        have hr1' : r = 2 * (r / 2) + 1 := by omega
        rw [hq1, TauCeti.thueMorse_two_mul_add_one,
          thueMorse_two_pow_mul_add k q (r / 2) (by omega)]
        conv_rhs => rw [hr1', TauCeti.thueMorse_two_mul_add_one]
        cases TauCeti.thueMorse q <;> cases TauCeti.thueMorse (r / 2) <;> rfl
private def thueMorseScales12 : Finset (Composition 12) :=
  (Finset.range 32).image fun k₀ ↦
    firstSymbolRuleFactor (by omega) (fun i : Fin 12 ↦ TauCeti.thueMorse (k₀ + i.1))
private lemma firstSymbolRuleScales_thueMorse_eq {N : ℕ} (hN : 43 ≤ N) :
    firstSymbolRuleScales (by omega : 1 ≤ 12) (fun i : Fin N ↦ TauCeti.thueMorse i.1) =
      thueMorseScales12 := by
  have hxor : ∀ c : Bool, Function.Injective (xor c) := fun c a b h ↦ by
    cases c <;> cases a <;> cases b <;> simp_all
  ext s; simp only [firstSymbolRuleScales, thueMorseScales12, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_range]
  refine ⟨fun ⟨k₀, hk₀⟩ ↦ ?_, fun ⟨k₀, hk₀, hs⟩ ↦ ⟨⟨k₀, by omega⟩, by simpa using hs⟩⟩
  let q := k₀.1 / 16; let r := k₀.1 % 16
  have hqr : 16 * q + r = k₀.1 := Nat.div_add_mod k₀.1 16
  have hr : r < 16 := Nat.mod_lt k₀.1 (by omega)
  have h16 : ∀ a b, b < 16 →
      TauCeti.thueMorse (16 * a + b) = xor (TauCeti.thueMorse a) (TauCeti.thueMorse b) :=
    thueMorse_two_pow_mul_add 4
  have htm1 : TauCeti.thueMorse 1 = true := TauCeti.thueMorse_one
  have htm2 : TauCeti.thueMorse 2 = true := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, TauCeti.thueMorse_two_mul, TauCeti.thueMorse_one]
  by_cases hstep : TauCeti.thueMorse (q + 1) = TauCeti.thueMorse q
  · refine ⟨16 + r, by omega, hk₀ ▸ (?_ : firstSymbolRuleFactor _ _ = _).symm⟩
    rw [show (fun i : Fin 12 ↦ TauCeti.thueMorse (k₀.1 + i.1)) =
        fun i : Fin 12 ↦
          xor (xor (TauCeti.thueMorse q) true) (TauCeti.thueMorse (16 + r + i.1)) by
      ext i; by_cases hi : r + i.1 < 16
      · rw [show k₀.1 + i.1 = 16 * q + (r + i.1) by omega,
          show 16 + r + i.1 = 16 * 1 + (r + i.1) by omega, h16 q _ hi, h16 1 _ hi, htm1]
        cases TauCeti.thueMorse q <;> cases TauCeti.thueMorse (r + i.1) <;> rfl
      · have hi' : r + i.1 - 16 < 16 := by have := i.2; omega
        rw [show k₀.1 + i.1 = 16 * (q + 1) + (r + i.1 - 16) by omega,
          show 16 + r + i.1 = 16 * 2 + (r + i.1 - 16) by omega, h16 (q + 1) _ hi',
          h16 2 _ hi', hstep, htm2]
        cases TauCeti.thueMorse q <;> cases TauCeti.thueMorse (r + i.1 - 16) <;> rfl]
    exact firstSymbolRuleFactor_comp_injective (by omega) _ (hxor _)
  · refine ⟨r, by omega, hk₀ ▸ (?_ : firstSymbolRuleFactor _ _ = _).symm⟩
    have hne : TauCeti.thueMorse (q + 1) = xor (TauCeti.thueMorse q) true := by
      cases h1 : TauCeti.thueMorse (q + 1) <;> cases h2 : TauCeti.thueMorse q <;> simp_all
    rw [show (fun i : Fin 12 ↦ TauCeti.thueMorse (k₀.1 + i.1)) =
        fun i : Fin 12 ↦ xor (TauCeti.thueMorse q) (TauCeti.thueMorse (r + i.1)) by
      ext i; by_cases hi : r + i.1 < 16
      · rw [show k₀.1 + i.1 = 16 * q + (r + i.1) by omega, h16 q _ hi]
      · have hi' : r + i.1 - 16 < 16 := by have := i.2; omega
        have hl : k₀.1 + i.1 = 16 * (q + 1) + (r + i.1 - 16) := by omega
        have hr2 : r + i.1 = 16 * 1 + (r + i.1 - 16) := by omega
        rw [hl, h16 (q + 1) _ hi', hne]; conv_rhs => rw [hr2, h16 1 _ hi', htm1]
        cases TauCeti.thueMorse q <;> cases TauCeti.thueMorse (r + i.1 - 16) <;> rfl]
    exact firstSymbolRuleFactor_comp_injective (by omega) _ (hxor _)
private def tmBlocks12 (k₀ : ℕ) : List ℕ :=
  gaps1 (List.ofFn fun i : Fin 11 ↦
    decide ((Nat.digits 2 (k₀ + (i.1 + 1))).sum % 2 = 1) ==
      decide ((Nat.digits 2 k₀).sum % 2 = 1))
private lemma image_blocks_thueMorseScales12 :
    thueMorseScales12.image Composition.blocks = (Finset.range 32).image tmBlocks12 := by
  rw [thueMorseScales12, Finset.image_image]
  exact Finset.image_congr fun _ _ ↦ by
    simp [firstSymbolRuleFactor, tmBlocks12, TauCeti.thueMorse_def]
/-- Every prefix of length `N ≥ 43` of the Thue-Morse sequence induces `18` scales in 12-TET
under the First Symbol Rule. -/
theorem card_firstSymbolRuleScales_thueMorse_12 {N : ℕ} (hN : 43 ≤ N) :
    (firstSymbolRuleScales (by omega : 1 ≤ 12) (fun i : Fin N ↦ TauCeti.thueMorse i.1)).card =
      18 := by
  rw [firstSymbolRuleScales_thueMorse_eq hN, ← Finset.card_image_of_injective _ blocks_injective,
    image_blocks_thueMorseScales12]; decide
/-- The mode orbits of the `18` Thue-Morse First Symbol Rule scales contain `49` scales in
12-TET. -/
theorem card_biUnion_modeOrbit_thueMorse_12 {N : ℕ} (hN : 43 ≤ N) :
    ((firstSymbolRuleScales (by omega : 1 ≤ 12)
      (fun i : Fin N ↦ TauCeti.thueMorse i.1)).biUnion modeOrbit).card = 49 := by
  rw [firstSymbolRuleScales_thueMorse_eq hN, ← Finset.card_image_of_injective _ blocks_injective]
  let reps : Finset (List ℕ) :=
    {[1, 1, 1, 3, 1, 2, 3], [1, 1, 1, 3, 2, 1, 3], [1, 1, 2, 1, 2, 3, 2],
     [1, 1, 2, 3, 2, 1, 2], [1, 2, 2, 2, 3, 2], [1, 2, 3, 1, 2, 3],
     [1, 2, 3, 1, 3, 2], [1, 2, 3, 2, 1, 3]}
  have himg : ((Finset.range 32).image tmBlocks12).image blockOrbit = reps.image blockOrbit := by
    decide
  have hbi : (thueMorseScales12.biUnion modeOrbit).image Composition.blocks =
      reps.biUnion blockOrbit := by
    have h1 := Finset.ext_iff.mp himg; ext l; simp only [Finset.mem_image, Finset.mem_biUnion]
    refine ⟨fun ⟨t, ⟨s, hs, hts⟩, hlt⟩ ↦ ?_, fun ⟨b, hb, hlb⟩ ↦ ?_⟩
    · have hsa : s.blocks ∈ (Finset.range 32).image tmBlocks12 :=
        image_blocks_thueMorseScales12 ▸ Finset.mem_image_of_mem _ hs
      rcases Finset.mem_image.mp ((h1 (blockOrbit s.blocks)).mp (Finset.mem_image_of_mem _ hsa))
        with ⟨b, hb, hsb⟩
      exact ⟨b, hb, hsb ▸ hlt ▸ mem_modeOrbit_iff_blocks.mp hts⟩
    · rcases Finset.mem_image.mp ((h1 (blockOrbit b)).mpr (Finset.mem_image_of_mem _ hb))
        with ⟨a, ha, hab⟩
      rcases Finset.mem_image.mp (image_blocks_thueMorseScales12.symm ▸ ha) with ⟨s, hs, hsa⟩
      rcases Finset.mem_image.mp (image_blocks_modeOrbit s ▸ hsa.symm ▸ hab ▸ hlb) with
        ⟨t, hts, hlt⟩
      exact ⟨t, ⟨s, hs, hts⟩, hlt⟩
  have hdisj : (reps : Set (List ℕ)).PairwiseDisjoint blockOrbit :=
    fun a ha b hb hab ↦ (by decide : ∀ x ∈ reps, ∀ y ∈ reps, x ≠ y →
      Disjoint (blockOrbit x) (blockOrbit y)) a ha b hb hab
  rw [hbi, Finset.card_biUnion hdisj]; decide

/-! ### Example 9: Minor and major third (`3` and `4`) scale and mode counts -/

/-- Recursive count of compositions of `n` of length `k` whose blocks all satisfy
`forbid b = false`. -/
def avoidLengthCount (forbid : ℕ → Bool) : ℕ → ℕ → ℕ
  | n, 0 => if n = 0 then 1 else 0
  | n, k + 1 =>
    (Finset.Icc 1 (n - k)).sum fun b ↦
      if forbid b = false then avoidLengthCount forbid (n - b) k else 0
/-- Total count of compositions of `n` (`1 ≤ n`) whose blocks all satisfy `forbid b = false`. -/
def avoidCount (forbid : ℕ → Bool) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum fun k ↦ avoidLengthCount forbid n k
/-- `avoidLengthCount forbid n k` equals the cardinality of length-`k` compositions of `n`
avoiding all blocks with `forbid b = true`. -/
theorem card_compositionsOfLength_avoid (forbid : ℕ → Bool) :
    ∀ k n : ℕ,
      ((compositionsOfLength n k).filter fun s ↦ ∀ b ∈ s.blocks, forbid b = false).card =
        avoidLengthCount forbid n k
  | 0, n => by
    simp only [avoidLengthCount]; rcases n with _ | n
    · rw [show ((compositionsOfLength 0 0).filter fun s ↦ ∀ b ∈ s.blocks, forbid b = false) =
          {Composition.ones 0} by
        ext s; simp only [Finset.mem_filter, mem_compositionsOfLength, Finset.mem_singleton]
        exact ⟨fun _ ↦ Composition.ext (by simp [s.blocks_eq_nil]), fun h ↦ by subst h; simp⟩,
        Finset.card_singleton]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro s hs; have := mem_compositionsOfLength.mp (Finset.mem_filter.mp hs).1
      have := s.length_pos_iff.mpr (Nat.succ_pos n); omega
  | k + 1, n => by
    simp only [avoidLengthCount]
    let A := (compositionsOfLength n (k + 1)).filter fun s ↦ ∀ b ∈ s.blocks, forbid b = false
    have hhead : ∀ s ∈ A, s.blocks.headD 0 ∈ Finset.Icc 1 (n - k) := fun s hs ↦ by
      have hlen : s.blocks.length = k + 1 := mem_compositionsOfLength.mp (Finset.mem_filter.mp hs).1
      rcases hblk : s.blocks with _ | ⟨a, t⟩
      · simp [hblk] at hlen
      · have := s.blocks_pos (hblk ▸ List.mem_cons_self)
        have : t.length ≤ t.sum := List.length_le_sum_of_one_le t fun x hx ↦
          s.blocks_pos (hblk ▸ List.mem_cons_of_mem a hx)
        have : a + t.sum = n := by simpa [hblk] using s.blocks_sum
        simp [hblk] at hlen; rw [Finset.mem_Icc]; simp only [List.headD_cons]; omega
    rw [Finset.card_eq_sum_card_fiberwise hhead]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb; split_ifs with hfb
    · rw [← card_compositionsOfLength_avoid forbid k (n - b)]
      refine Finset.card_bij (fun s hs ↦
        ({ blocks := s.blocks.tail, blocks_pos := fun hx ↦ s.blocks_pos (List.mem_of_mem_tail hx)
           blocks_sum := by
             have hm := Finset.mem_filter.mp hs
             have hl : s.blocks.length = k + 1 :=
               mem_compositionsOfLength.mp (Finset.mem_filter.mp hm.1).1
             rcases hblk : s.blocks with _ | ⟨a, t⟩
             · simp [hblk] at hl
             · have : a = b := by simpa [hblk] using hm.2
               have : a + t.sum = n := by simpa [hblk] using s.blocks_sum
               simp only [List.tail_cons]; omega } : Composition (n - b)))
        (fun s hs ↦ by
          have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
          have hlen : s.blocks.length = k + 1 := mem_compositionsOfLength.mp h1.1
          simp only [Finset.mem_filter, mem_compositionsOfLength]
          exact ⟨by change s.blocks.tail.length = k; change s.blocks.length = k + 1 at hlen
                    rw [List.length_tail, hlen]; rfl,
            fun x hx ↦ h1.2 x (List.mem_of_mem_tail hx)⟩)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          have htail : s₁.blocks.tail = s₂.blocks.tail := congrArg Composition.blocks heq
          have hm₁ := Finset.mem_filter.mp hs₁; have hm₂ := Finset.mem_filter.mp hs₂
          have hl₁ : s₁.blocks.length = k + 1 :=
            mem_compositionsOfLength.mp (Finset.mem_filter.mp hm₁.1).1
          have hl₂ : s₂.blocks.length = k + 1 :=
            mem_compositionsOfLength.mp (Finset.mem_filter.mp hm₂.1).1
          rcases hb₁ : s₁.blocks with _ | ⟨a₁, t₁⟩
          · simp [hb₁] at hl₁
          · rcases hb₂ : s₂.blocks with _ | ⟨a₂, t₂⟩
            · simp [hb₂] at hl₂
            · have h1 : a₁ = b := by simpa [hb₁] using hm₁.2
              have h2 : a₂ = b := by simpa [hb₂] using hm₂.2
              have ht : t₁ = t₂ := by simpa [hb₁, hb₂] using htail
              exact Composition.ext (by rw [hb₁, hb₂, h1, h2, ht]))
        fun u hu ↦ by
          have hu' := Finset.mem_filter.mp hu
          have hulen : u.blocks.length = k := mem_compositionsOfLength.mp hu'.1
          refine ⟨⟨b :: u.blocks, fun hx ↦ (List.mem_cons.mp hx).elim (by omega) u.blocks_pos,
            by simp [u.blocks_sum]; omega⟩, ?_, Composition.ext rfl⟩
          simp only [A, Finset.mem_filter, mem_compositionsOfLength]
          exact ⟨⟨by change (b :: u.blocks).length = k + 1; simp [hulen],
            fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hfb) (hu'.2 x)⟩, rfl⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs; have hmem := Finset.mem_filter.mp hs; have h1 := Finset.mem_filter.mp hmem.1
      have hlen : s.blocks.length = k + 1 := mem_compositionsOfLength.mp h1.1
      rcases hblk : s.blocks with _ | ⟨a, _⟩
      · simp [hblk] at hlen
      · have hab : a = b := by simpa [hblk] using hmem.2
        exact hfb (hab ▸ h1.2 a (hblk ▸ List.mem_cons_self))
/-- For `1 ≤ n`, `avoidCount forbid n` equals the cardinality of compositions of `n` avoiding
all blocks with `forbid b = true`. -/
theorem card_compositions_avoid (forbid : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun s : Composition n ↦ ∀ b ∈ s.blocks, forbid b = false).card =
      avoidCount forbid n := by
  rw [avoidCount, Finset.card_eq_sum_card_fiberwise (t := Finset.Icc 1 n) (f := Composition.length)
    (fun s _ ↦ Finset.mem_Icc.mpr ⟨s.length_pos_iff.mpr (by omega), s.length_le⟩)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← card_compositionsOfLength_avoid]; congr 1; ext s; simp [and_comm]
private def avoidDPTable (forbid : ℕ → Bool) : ℕ → List ℕ
  | 0 => List.ofFn fun n : Fin 13 ↦ if n.1 = 0 then 1 else 0
  | k + 1 => List.ofFn fun n : Fin 13 ↦
      (Finset.Icc 1 n.1).sum fun b ↦
        if forbid b = false then (avoidDPTable forbid k).getD (n.1 - b) 0 else 0
private lemma avoidDPTable_getD (forbid : ℕ → Bool) :
    ∀ (k n : ℕ), n ≤ 12 → (avoidDPTable forbid k).getD n 0 = avoidLengthCount forbid n k
  | 0, n, hn => by
    have hlt : n < 13 := by omega
    simp only [avoidDPTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, avoidLengthCount]
  | k + 1, n, hn => by
    have hlt : n < 13 := by omega
    simp only [avoidDPTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, avoidLengthCount]
    rw [Finset.sum_congr rfl fun b _ ↦ by
      rw [← List.getD_eq_getElem?_getD, avoidDPTable_getD forbid k (n - b) (by omega)]]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n k))
      fun b hb hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hb hnot
    have h0 : avoidLengthCount forbid (n - b) k = 0 := by
      rw [← card_compositionsOfLength_avoid, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro s hs; have := mem_compositionsOfLength.mp (Finset.mem_filter.mp hs).1
      have := s.length_le; omega
    simp [h0]
private lemma card_avoid_eq_dp (forbid : ℕ → Bool) :
    (Finset.univ.filter fun s : Composition 12 ↦ ∀ b ∈ s.blocks, forbid b = false).card =
      (Finset.Icc 1 12).sum fun k ↦ (avoidDPTable forbid k).getD 12 0 := by
  rw [card_compositions_avoid forbid (by omega), avoidCount]
  exact Finset.sum_congr rfl fun k _ ↦ (avoidDPTable_getD forbid k 12 le_rfl).symm
private lemma transversalDim_avoid_eq_dp (forbid : ℕ → Bool) :
    transversalDim
        (Finset.univ.filter fun s : Composition 12 ↦ ∀ b ∈ s.blocks, forbid b = false) =
      (Finset.Icc 1 12).sum fun k ↦
        ((Finset.range k).sum fun r ↦
          if (k / Nat.gcd k r) ∣ 12 then
            (avoidDPTable forbid (Nat.gcd k r)).getD (12 / (k / Nat.gcd k r)) 0
          else 0) / k := by
  rw [transversalDim_eq_sum_sliceByLength (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  rw [show sliceByLength (Finset.univ.filter fun s : Composition 12 ↦
        ∀ b ∈ s.blocks, forbid b = false) k =
      (compositionsOfLength 12 k).filter fun s ↦ ∀ b ∈ s.blocks, forbid b = false by
        ext s; simp [and_comm],
    ← Nat.mul_div_cancel_left (transversalDim _) hk.1,
    burnside_invariant_length (n := 12) (k := k) (by omega) _
      (fun _ hs ↦ mem_compositionsOfLength.mp (Finset.mem_filter.mp hs).1)
      (fun s hs ↦ by
        rcases Finset.mem_filter.mp hs with ⟨h1, h2⟩
        rw [Finset.mem_filter, mem_compositionsOfLength, cyclicShift_length]
        exact ⟨mem_compositionsOfLength.mp h1,
          fun b hb ↦ h2 b (List.mem_rotate.mp (cyclicShift_blocks s ▸ hb))⟩)]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [card_fixed_cyclicShift_pred (fun b ↦ forbid b = false) hk.1]
  split_ifs with hdvd
  · rw [card_compositionsOfLength_avoid, avoidDPTable_getD forbid _ _ (Nat.div_le_self 12 _)]
  · rfl
private lemma transversalDim_union_add_inter {n : ℕ} (A B : Finset (Composition n))
    (hB : ∀ s ∈ B, cyclicShift s ∈ B) :
    transversalDim (A ∪ B) + transversalDim (A ∩ B) = transversalDim A + transversalDim B := by
  have hinter : (A ∩ B).image modeOrbit = A.image modeOrbit ∩ B.image modeOrbit := by
    ext O; simp only [Finset.mem_image, Finset.mem_inter]
    exact ⟨fun ⟨s, ⟨hA, hB'⟩, hO⟩ ↦ ⟨⟨s, hA, hO⟩, ⟨s, hB', hO⟩⟩,
      fun ⟨⟨a, ha, hOa⟩, ⟨b, hb, hOb⟩⟩ ↦ ⟨a, ⟨ha, mem_of_mem_modeOrbit_of_inv hB hb
        (by rw [hOb, ← hOa]; exact self_mem_modeOrbit a)⟩, hOa⟩⟩
  simp only [transversalDim_def, Finset.image_union, hinter]
  exact Finset.card_union_add_card_inter _ _
private lemma transversalDim_compl_add {n : ℕ} (A : Finset (Composition n))
    (hA : ∀ s ∈ A, cyclicShift s ∈ A) :
    transversalDim A + transversalDim Aᶜ =
      transversalDim (Finset.univ : Finset (Composition n)) := by
  have h := transversalDim_union_add_inter Aᶜ A hA
  rw [show Aᶜ ∪ A = Finset.univ by ext; simp, show Aᶜ ∩ A = ∅ by ext; simp,
    show transversalDim (∅ : Finset (Composition n)) = 0 by simp [transversalDim_def],
    add_zero, add_comm] at h
  exact h.symm
/-- Exact 12-TET counts for scales and mode classes having minor thirds (`3`) and/or major
thirds (`4`): `282` scales (`52` mode classes) with both, and `1520` scales (`259` mode classes)
with at least one. -/
theorem counts_minor_major_thirds_12 :
    (Finset.univ.filter fun s : Composition 12 ↦
        1 ≤ intervalCount 3 s ∧ 1 ≤ intervalCount 4 s).card = 282 ∧
    transversalDim (Finset.univ.filter fun s : Composition 12 ↦
        1 ≤ intervalCount 3 s ∧ 1 ≤ intervalCount 4 s) = 52 ∧
    (Finset.univ.filter fun s : Composition 12 ↦
        1 ≤ intervalCount 3 s ∨ 1 ≤ intervalCount 4 s).card = 1520 ∧
    transversalDim (Finset.univ.filter fun s : Composition 12 ↦
        1 ≤ intervalCount 3 s ∨ 1 ≤ intervalCount 4 s) = 259 := by
  let A3 := Finset.univ.filter fun s : Composition 12 ↦ ∀ b ∈ s.blocks, (b == 3) = false
  let A4 := Finset.univ.filter fun s : Composition 12 ↦ ∀ b ∈ s.blocks, (b == 4) = false
  let A34 := Finset.univ.filter fun s : Composition 12 ↦
    ∀ b ∈ s.blocks, (b == 3 || b == 4) = false
  have hA3_c : A3.card = 885 := by rw [card_avoid_eq_dp]; decide
  have hA4_c : A4.card = 1409 := by rw [card_avoid_eq_dp]; decide
  have hA34_c : A34.card = 528 := by rw [card_avoid_eq_dp]; decide
  have hA3_t : transversalDim A3 = 156 := by rw [transversalDim_avoid_eq_dp]; decide
  have hA4_t : transversalDim A4 = 235 := by rw [transversalDim_avoid_eq_dp]; decide
  have hA34_t : transversalDim A34 = 92 := by rw [transversalDim_avoid_eq_dp]; decide
  have hiff (m : ℕ) (s : Composition 12) :
      (∀ b ∈ s.blocks, (b == m) = false) ↔ ¬ 1 ≤ intervalCount m s := by
    simp only [intervalCount_def, not_le, Nat.lt_one_iff, List.count_eq_zero,
      beq_eq_false_iff_ne]
    exact ⟨fun h hm ↦ h m hm rfl, fun h b hb he ↦ h (he ▸ hb)⟩
  have h3_iff (s : Composition 12) : s ∈ A3 ↔ ¬ 1 ≤ intervalCount 3 s := by
    simpa [A3] using hiff 3 s
  have h4_iff (s : Composition 12) : s ∈ A4 ↔ ¬ 1 ≤ intervalCount 4 s := by
    simpa [A4] using hiff 4 s
  have hA34_eq : A34 = A3 ∩ A4 := by
    ext s; simp only [A34, A3, A4, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_false_iff]
    exact ⟨fun h ↦ ⟨fun b hb ↦ (h b hb).1, fun b hb ↦ (h b hb).2⟩,
      fun ⟨h1, h2⟩ b hb ↦ ⟨h1 b hb, h2 b hb⟩⟩
  have hA3_inv : ∀ s ∈ A3, cyclicShift s ∈ A3 := fun s hs ↦ by
    rw [h3_iff, intervalCount_cyclicShift]; exact (h3_iff s).mp hs
  have hA4_inv : ∀ s ∈ A4, cyclicShift s ∈ A4 := fun s hs ↦ by
    rw [h4_iff, intervalCount_cyclicShift]; exact (h4_iff s).mp hs
  have hOr_eq : (Finset.univ.filter fun s : Composition 12 ↦
      1 ≤ intervalCount 3 s ∨ 1 ≤ intervalCount 4 s) = A34ᶜ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hA34_eq,
      Finset.mem_inter, h3_iff, h4_iff]; tauto
  have hAnd_eq : (Finset.univ.filter fun s : Composition 12 ↦
      1 ≤ intervalCount 3 s ∧ 1 ≤ intervalCount 4 s) = (A3 ∪ A4)ᶜ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_union, h3_iff, h4_iff]; tauto
  have hcard12 : Fintype.card (Composition 12) = 2048 := by rw [composition_card]; decide
  have hc1 := Finset.card_add_card_compl A34; have hc2 := Finset.card_union_add_card_inter A3 A4
  have hc3 := Finset.card_add_card_compl (A3 ∪ A4)
  have ht1 := transversalDim_compl_add A34 fun s hs ↦ by
    rw [hA34_eq, Finset.mem_inter] at hs ⊢; exact ⟨hA3_inv s hs.1, hA4_inv s hs.2⟩
  have ht2 := transversalDim_union_add_inter A3 A4 hA4_inv
  have ht3 := transversalDim_compl_add (A3 ∪ A4) fun s hs ↦ by
    rw [Finset.mem_union] at hs ⊢; exact hs.imp (hA3_inv s) (hA4_inv s)
  rw [← hA34_eq] at hc2 ht2
  rw [hcard12, hA34_c] at hc1; rw [hcard12] at hc3; rw [hA3_c, hA4_c, hA34_c] at hc2
  rw [transversalDim_univ_12, hA34_t] at ht1; rw [transversalDim_univ_12] at ht3
  rw [hA3_t, hA4_t, hA34_t] at ht2
  have r1 : (A3 ∪ A4)ᶜ.card = 282 := by omega
  have r2 : transversalDim (A3 ∪ A4)ᶜ = 52 := by omega
  have r3 : A34ᶜ.card = 1520 := by omega
  have r4 : transversalDim A34ᶜ = 259 := by omega
  rw [hAnd_eq, hOr_eq]; exact ⟨r1, r2, r3, r4⟩
end Papers.arxiv_2507_00071
