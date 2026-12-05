module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05260.SpaceAndTime
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Current-Window `D_{W_t}` Form of Theorem 2

Constructs an explicit family of strictly injective Euclidean streams proving that Theorem 2
(`thm:space`, `main.tex:587-618`) of Ceccarello, Pietracaprina, Pucci, and Visonà, *"Fair Center
Clustering in Sliding Windows"* (`arXiv:2503.05260`), cannot hold with the current-window doubling
dimension `D_{W_t}` alone: orphan representatives in `O_{γ,t} ⊆ R_{γ,t}` can inherit attractors
created during an earlier high-dimensional window `W_{t'}` (`t - n < t' < t`) even when the
current window `W_t` is 1-dimensional (`D_{W_t} ≤ 2`).

## Main results

* `theorem_space_literal_counterexample`: unconditional Euclidean counterexample showing that for
  every `ε ∈ (0, 1)`, `β > 0`, `α ≥ 0`, and claimed constant `C : ℝ`, there exists an explicit
  strictly injective stream in `EuclideanSpace ℝ (Fin m)` whose exact aspect ratio `Δ` is attained
  and whose current window satisfies `D_{W_t} ≤ 2`, yet `totalWorkingMemory` strictly exceeds
  `C * k^2 * (log Δ / log (1 + β) + 3) * (c / ε)^{D_{W_t}}`.
-/

public section

namespace Papers.arxiv_2503_05260

/-! ### Euclidean basis distances and 1-axis doubling dimension -/

private lemma dist_single_same {m : ℕ} (i : Fin m) (a b : ℝ) :
    dist (EuclideanSpace.single i a) (EuclideanSpace.single i b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ j : Fin m, dist ((EuclideanSpace.single i a) j)
      ((EuclideanSpace.single i b) j) ^ 2 = (a - b) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [Real.dist_eq]
    · intro j _ hji
      simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma dist_single_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b : ℝ) :
    dist (EuclideanSpace.single i a) (EuclideanSpace.single j b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ l : Fin m, dist ((EuclideanSpace.single i a) l)
      ((EuclideanSpace.single j b) l) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j,
        dist ((EuclideanSpace.single i a) l) ((EuclideanSpace.single j b) l) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hli, hlj]
    rw [hrest, add_zero]
    simp [hij, hij.symm, Real.dist_eq]
  rw [hsum]

/-- Any finite subset of a single coordinate axis `{EuclideanSpace.single 0 x}` in Euclidean space
has doubling dimension at most `2`. -/
private lemma hasDoublingDim_axis_two {m : ℕ} [NeZero m] {W : Finset (EuclideanSpace ℝ (Fin m))}
    (haxis : ∀ p ∈ W, ∃ t : ℝ, p = EuclideanSpace.single (0 : Fin m) t) :
    HasDoublingDim W 2 := by
  classical
  rw [hasDoublingDim_iff]
  refine ⟨by norm_num, fun x hx R hR ↦ ?_⟩
  obtain ⟨tx, rfl⟩ := haxis x hx
  let P : Fin 4 → ℝ → Prop := fun b t ↦
    match b with
    | ⟨0, _⟩ => tx - R ≤ t ∧ t ≤ tx - R / 2
    | ⟨1, _⟩ => tx - R / 2 ≤ t ∧ t ≤ tx
    | ⟨2, _⟩ => tx ≤ t ∧ t ≤ tx + R / 2
    | ⟨3, _⟩ => tx + R / 2 ≤ t ∧ t ≤ tx + R
  let I : Fin 4 → Finset (EuclideanSpace ℝ (Fin m)) := fun b ↦
    W.filter fun p ↦ P b (p (0 : Fin m))
  let C : Finset (EuclideanSpace ℝ (Fin m)) :=
    Finset.univ.biUnion fun b : Fin 4 ↦
      if h : (I b).Nonempty then {Classical.choose h} else ∅
  refine ⟨C, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, _, hcb⟩ := Finset.mem_biUnion.mp hc
    by_cases hne : (I b).Nonempty
    · simp only [hne, ↓reduceDIte, Finset.mem_singleton] at hcb
      rw [hcb]
      exact (Finset.mem_filter.mp (Classical.choose_spec hne)).1
    · simp only [hne, ↓reduceDIte, Finset.notMem_empty] at hcb
  · have hle : C.card ≤ ∑ b : Fin 4,
        (if h : (I b).Nonempty then ({Classical.choose h} : Finset _).card else 0) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ ?_)
      split_ifs <;> simp
    have hsum4 : (∑ b : Fin 4,
        if h : (I b).Nonempty then ({Classical.choose h} : Finset _).card else 0) ≤ 4 := by
      have : ∀ b : Fin 4,
          (if h : (I b).Nonempty then ({Classical.choose h} : Finset _).card else 0) ≤ 1 := by
        intro b; split_ifs <;> simp
      exact (Finset.sum_le_sum fun b _ ↦ this b).trans (by simp)
    norm_num; exact hle.trans hsum4
  · intro p hp hxp
    obtain ⟨tp, rfl⟩ := haxis p hp
    rw [dist_single_same] at hxp
    have hbounds : tx - R ≤ tp ∧ tp ≤ tx + R := by
      have := abs_le.mp hxp; constructor <;> linarith
    have hp0 : (EuclideanSpace.single (0 : Fin m) tp) (0 : Fin m) = tp := by simp
    have hmemI : ∀ b p, p ∈ I b ↔ p ∈ W ∧ P b (p (0 : Fin m)) := fun b p ↦ Finset.mem_filter
    have hex_b : ∃ b : Fin 4, EuclideanSpace.single (0 : Fin m) tp ∈ I b := by
      by_cases h1 : tp ≤ tx - R / 2
      · refine ⟨⟨0, by decide⟩, (hmemI ⟨0, by decide⟩ _).mpr ⟨hp, ?_⟩⟩
        rw [hp0]; exact ⟨by linarith, h1⟩
      · by_cases h2 : tp ≤ tx
        · refine ⟨⟨1, by decide⟩, (hmemI ⟨1, by decide⟩ _).mpr ⟨hp, ?_⟩⟩
          rw [hp0]; exact ⟨by linarith, h2⟩
        · by_cases h3 : tp ≤ tx + R / 2
          · refine ⟨⟨2, by decide⟩, (hmemI ⟨2, by decide⟩ _).mpr ⟨hp, ?_⟩⟩
            rw [hp0]; exact ⟨by linarith, h3⟩
          · refine ⟨⟨3, by decide⟩, (hmemI ⟨3, by decide⟩ _).mpr ⟨hp, ?_⟩⟩
            rw [hp0]; exact ⟨by linarith, by linarith⟩
    obtain ⟨b, hpb⟩ := hex_b
    have hne : (I b).Nonempty := ⟨_, hpb⟩
    let c := Classical.choose hne
    have hcI : c ∈ I b := Classical.choose_spec hne
    have hcW : c ∈ W := (Finset.mem_filter.mp hcI).1
    obtain ⟨tc, hceq⟩ := haxis c hcW
    have hcC : c ∈ C := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by simp [hne, c]⟩
    refine ⟨c, hcC, ?_⟩
    rw [hceq, dist_single_same]
    have hpc : P b tp := by simpa [hp0] using (Finset.mem_filter.mp hpb).2
    have hcc : P b tc := by simpa [hceq] using (Finset.mem_filter.mp hcI).2
    fin_cases b
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith

/-! ### Explicit counterexample stream and its distance geometry -/

private noncomputable def counterStream (M : ℕ) (δ : ℝ) : ℕ → EuclideanSpace ℝ (Fin (M + 1)) :=
  fun s ↦
    if s = 1 then EuclideanSpace.single 0 (-1)
    else if h : 2 ≤ s ∧ s ≤ M + 1 then
      EuclideanSpace.single ⟨s - 1, by omega⟩ ((2 / 5 : ℝ) * δ)
    else if M + 2 ≤ s ∧ s ≤ 3 * M + 1 then
      EuclideanSpace.single 0 ((((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ))
    else 0

private lemma counterStream_one (M : ℕ) (δ : ℝ) :
    counterStream M δ 1 = EuclideanSpace.single 0 (-1) := by
  simp [counterStream]

private lemma counterStream_a {M : ℕ} (δ : ℝ) {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ M + 1) :
    counterStream M δ s = EuclideanSpace.single ⟨s - 1, by omega⟩ ((2 / 5 : ℝ) * δ) := by
  have h1 : s ≠ 1 := by omega
  simp [counterStream, h1, hs1, hs2]

private lemma counterStream_c {M : ℕ} (δ : ℝ) {s : ℕ} (hs1 : M + 2 ≤ s) (hs2 : s ≤ 3 * M + 1) :
    counterStream M δ s =
      EuclideanSpace.single 0 ((((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ)) := by
  have h1 : s ≠ 1 := by omega
  have h2 : ¬ (2 ≤ s ∧ s ≤ M + 1) := by omega
  simp [counterStream, h1, h2, hs1, hs2]

private lemma counterStream_dist_1_a {M : ℕ} {δ : ℝ} {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ M + 1) :
    dist (counterStream M δ 1) (counterStream M δ s) =
      Real.sqrt (1 + ((2 / 5 : ℝ) * δ) ^ 2) := by
  rw [counterStream_one, counterStream_a δ hs1 hs2]
  have hne : (0 : Fin (M + 1)) ≠ ⟨s - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [dist_single_ne hne]; ring_nf

private lemma counterStream_dist_1_c {M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) {s : ℕ}
    (hs1 : M + 2 ≤ s) (hs2 : s ≤ 3 * M + 1) :
    dist (counterStream M δ 1) (counterStream M δ s) =
      1 + (((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ) := by
  rw [counterStream_one, counterStream_c δ hs1 hs2, dist_single_same]
  have hpos : 0 ≤ (((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ) := by positivity
  rw [abs_of_nonpos (by linarith)]; ring

private lemma counterStream_dist_a_a {M : ℕ} {δ : ℝ} {u v : ℕ}
    (hu1 : 2 ≤ u) (hu2 : u ≤ M + 1) (hv1 : 2 ≤ v) (hv2 : v ≤ M + 1) (huv : u ≠ v) :
    dist (counterStream M δ u) (counterStream M δ v) =
      Real.sqrt (2 * ((2 / 5 : ℝ) * δ) ^ 2) := by
  rw [counterStream_a δ hu1 hu2, counterStream_a δ hv1 hv2]
  have hne : (⟨u - 1, by omega⟩ : Fin (M + 1)) ≠ ⟨v - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [dist_single_ne hne]; ring_nf

private lemma counterStream_dist_c_a {M : ℕ} {δ : ℝ} {s a : ℕ}
    (hs1 : M + 2 ≤ s) (hs2 : s ≤ 3 * M + 1) (ha1 : 2 ≤ a) (ha2 : a ≤ M + 1) :
    dist (counterStream M δ s) (counterStream M δ a) =
      Real.sqrt (((((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ)) ^ 2 +
        ((2 / 5 : ℝ) * δ) ^ 2) := by
  rw [counterStream_c δ hs1 hs2, counterStream_a δ ha1 ha2]
  have hne : (0 : Fin (M + 1)) ≠ ⟨a - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [dist_single_ne hne]

private lemma counterStream_dist_c_c {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) {u v : ℕ}
    (hu1 : M + 2 ≤ u) (hu2 : u ≤ 3 * M + 1) (hv1 : M + 2 ≤ v) (hv2 : v ≤ 3 * M + 1) :
    dist (counterStream M δ u) (counterStream M δ v) =
      |(((u - (M + 1) : ℕ) : ℝ) - ((v - (M + 1) : ℕ) : ℝ))| * (δ / (20 * (M : ℝ))) := by
  rw [counterStream_c δ hu1 hu2, counterStream_c δ hv1 hv2, dist_single_same]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hdmin_pos : 0 < δ / (20 * (M : ℝ)) := by positivity
  have hfact : (((u - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ) -
      (((v - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ) =
      (((u - (M + 1) : ℕ) : ℝ) - ((v - (M + 1) : ℕ) : ℝ)) * (δ / (20 * (M : ℝ))) := by ring
  rw [hfact, abs_mul, abs_of_pos hdmin_pos]

private lemma counterStream_bounds {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (counterStream M δ u) (counterStream M δ v)
    let dmin : ℝ := δ / (20 * (M : ℝ))
    let dmax : ℝ := 1 + δ / 10
    (∀ a, 2 ≤ a → a ≤ M + 1 → δ / 2 < d 1 a ∧ d 1 a ≤ dmax) ∧
    (∀ s, M + 2 ≤ s → s ≤ 3 * M + 1 → 1 < d 1 s ∧ d 1 s ≤ dmax) ∧
    (∀ u v, 2 ≤ u → u ≤ M + 1 → 2 ≤ v → v ≤ M + 1 → u ≠ v → δ / 2 < d u v ∧ d u v ≤ dmax) ∧
    (∀ s a, M + 2 ≤ s → s ≤ 3 * M + 1 → 2 ≤ a → a ≤ M + 1 → dmin ≤ d s a ∧ d s a ≤ δ / 2) ∧
    (∀ u v, M + 2 ≤ u → u ≤ 3 * M + 1 → M + 2 ≤ v → v ≤ 3 * M + 1 →
      d u v ≤ δ / 10 ∧ (u ≠ v → dmin ≤ d u v)) := by
  intro d dmin dmax
  have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hdmin_pos : 0 < dmin := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha1 ha2
    simp only [d, counterStream_dist_1_a ha1 ha2]
    refine ⟨(Real.lt_sqrt (by positivity)).mpr (by nlinarith), ?_⟩
    rw [Real.sqrt_le_left (by positivity)]; simp only [dmax]; nlinarith
  · intro s hs1 hs2
    simp only [d, counterStream_dist_1_c hδ0 hs1 hs2]
    have hs_pos : (1 : ℝ) ≤ ((s - (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ s - (M + 1))
    have hs_le : ((s - (M + 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : s - (M + 1) ≤ 2 * M)
    have hfrac_pos : 0 < ((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ) := by positivity
    have hfrac_le : ((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hs_le
    exact ⟨by nlinarith, by simp only [dmax]; nlinarith⟩
  · intro u v hu1 hu2 hv1 hv2 huv
    simp only [d, counterStream_dist_a_a hu1 hu2 hv1 hv2 huv]
    refine ⟨(Real.lt_sqrt (by positivity)).mpr (by nlinarith), ?_⟩
    rw [Real.sqrt_le_left (by positivity)]; simp only [dmax]; nlinarith
  · intro s a hs1 hs2 ha1 ha2
    simp only [d, counterStream_dist_c_a hs1 hs2 ha1 ha2]
    have hs_le : ((s - (M + 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : s - (M + 1) ≤ 2 * M)
    have hfrac_le : ((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hs_le
    have hfrac_nonneg : 0 ≤ ((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ) := by positivity
    constructor
    · rw [Real.le_sqrt (by positivity) (by positivity)]
      have hdm : dmin ≤ (2 / 5 : ℝ) * δ := by
        simp only [dmin]; rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    · rw [Real.sqrt_le_left (by positivity)]
      have hx_nonneg : 0 ≤ (((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ) := by
        positivity
      have hx_le : (((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ) ≤
          (1 / 10 : ℝ) * δ := by nlinarith
      nlinarith
  · intro u v hu1 hu2 hv1 hv2
    simp only [d, counterStream_dist_c_c hM hδ0 hu1 hu2 hv1 hv2]
    have hu_le : ((u - (M + 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : u - (M + 1) ≤ 2 * M)
    have hv_le : ((v - (M + 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : v - (M + 1) ≤ 2 * M)
    have hdiff_le : |(((u - (M + 1) : ℕ) : ℝ) - ((v - (M + 1) : ℕ) : ℝ))| ≤ 2 * (M : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    constructor
    · calc
        |(((u - (M + 1) : ℕ) : ℝ) - ((v - (M + 1) : ℕ) : ℝ))| * (δ / (20 * (M : ℝ)))
          ≤ (2 * (M : ℝ)) * (δ / (20 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiff_le (by positivity)
        _ = δ / 10 := by field_simp; ring
    · intro huv
      have habs : (1 : ℝ) ≤ |(((u - (M + 1) : ℕ) : ℝ) - ((v - (M + 1) : ℕ) : ℝ))| := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · have h1 : (u - (M + 1) : ℕ) + 1 ≤ v - (M + 1) := by omega
          have h2 : ((u - (M + 1) : ℕ) : ℝ) + 1 ≤ ((v - (M + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (v - (M + 1) : ℕ) + 1 ≤ u - (M + 1) := by omega
          have h2 : ((v - (M + 1) : ℕ) : ℝ) + 1 ≤ ((u - (M + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_pos (by linarith)]; linarith
      exact le_mul_of_one_le_left (by positivity) habs

private lemma counterStream_pair_bounds {M : ℕ} (hM : 2 ≤ M) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (counterStream M δ u) (counterStream M δ v)
    let dmin : ℝ := δ / (20 * (M : ℝ))
    let dmax : ℝ := 1 + δ / 10
    (∀ u ∈ Finset.Icc 1 (3 * M + 1), ∀ v ∈ Finset.Icc 1 (3 * M + 1),
      d u v ≤ dmax ∧ (u ≠ v → dmin ≤ d u v)) ∧
    (∃ u ∈ Finset.Icc 1 (3 * M + 1), ∃ v ∈ Finset.Icc 1 (3 * M + 1), d u v = dmin) ∧
    (∃ u ∈ Finset.Icc 1 (3 * M + 1), ∃ v ∈ Finset.Icc 1 (3 * M + 1), d u v = dmax) := by
  intro d dmin dmax
  obtain ⟨h1a, h1c, haa, hca, hcc⟩ := counterStream_bounds hM hδ0 hδ1
  have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hdmin_le_half : dmin ≤ δ / 2 := by
    simp only [dmin]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hdmin_le_one : dmin ≤ 1 := by linarith
  have hdmax_ge1 : 1 ≤ dmax := by simp only [dmax]; linarith
  have hsym : ∀ a b, d a b = d b a := fun a b ↦ dist_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨hu1, hut⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv1, hvt⟩ := Finset.mem_Icc.mp hv
    by_cases hu_eq1 : u = 1
    · subst hu_eq1
      by_cases hv_eq1 : v = 1
      · subst hv_eq1; exact ⟨by simp [d]; linarith, fun h ↦ absurd rfl h⟩
      · by_cases hv_a : v ≤ M + 1
        · have h := h1a v (by omega) hv_a; exact ⟨h.2, fun _ ↦ by linarith⟩
        · have h := h1c v (by omega) hvt; exact ⟨h.2, fun _ ↦ by linarith⟩
    · by_cases hu_a : u ≤ M + 1
      · by_cases hv_eq1 : v = 1
        · subst hv_eq1; have h := h1a u (by omega) hu_a; rw [hsym]
          exact ⟨h.2, fun _ ↦ by linarith⟩
        · by_cases hv_a : v ≤ M + 1
          · by_cases huv : u = v
            · subst huv; exact ⟨by simp [d]; linarith, fun h ↦ absurd rfl h⟩
            · have h := haa u v (by omega) hu_a (by omega) hv_a huv
              exact ⟨h.2, fun _ ↦ by linarith⟩
          · have h := hca v u (by omega) hvt (by omega) hu_a; rw [hsym]
            exact ⟨by linarith, fun _ ↦ h.1⟩
      · by_cases hv_eq1 : v = 1
        · subst hv_eq1; have h := h1c u (by omega) hut; rw [hsym]
          exact ⟨h.2, fun _ ↦ by linarith⟩
        · by_cases hv_a : v ≤ M + 1
          · have h := hca u v (by omega) hut (by omega) hv_a
            exact ⟨by linarith, fun _ ↦ h.1⟩
          · have h := hcc u v (by omega) hut (by omega) hvt
            exact ⟨by linarith, h.2⟩
  · refine ⟨M + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      M + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only [d]
    rw [counterStream_dist_c_c hM hδ0 (u := M + 2) (v := M + 3)
      (by omega) (by omega) (by omega) (by omega)]
    have h1 : M + 2 - (M + 1) = 1 := by omega
    have h2 : M + 3 - (M + 1) = 2 := by omega
    rw [h1, h2]; norm_num; rfl
  · refine ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      3 * M + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only [d]
    rw [counterStream_dist_1_c hδ0 (s := 3 * M + 1) (by omega) (by omega)]
    have h1 : 3 * M + 1 - (M + 1) = 2 * M := by omega
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    rw [h1]; simp only [dmax]; push_cast; field_simp

/-! ### Exact trace of `runGuess` at `γ = 1` on `counterStream M δ` -/

private lemma cleanup_noop_two (st : GuessState) (hcard : st.av.card ≤ 2) :
    (cleanupState 2 st).1 = st := by
  have hcl := cleanupState_cases 2 st
  dsimp only at hcl
  have hne4 : st.av.card ≠ 4 := by omega
  have hne3 : st.av.card ≠ 3 := by omega
  simp only [hne4, hne3, ↓reduceDIte] at hcl
  exact hcl

private lemma counterStream_val_noop {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (counterStream M δ u) (counterStream M δ v)
    let col : ℕ → Fin 1 := fun _ ↦ 0
    let cap : Fin 1 → ℕ := fun _ ↦ 2
    let stAt : ℕ → GuessState := fun s ↦ runGuess d col cap (2 * M) 2 δ 1 s
    ∀ s, s ≤ 3 * M →
      let st1 := (expireState (2 * M) (s + 1) (stAt s)).1
      let st2 := (updateValidationStep d 2 1 st1 (s + 1)).1
      st2.a = st1.a ∧ st2.r = st1.r ∧ st2.repsC = st1.repsC := by
  intro d col cap stAt
  obtain ⟨hPair, _, _⟩ := counterStream_pair_bounds hM hδ0 hδ1
  obtain ⟨_, _, _, _, hcc⟩ := counterStream_bounds hM hδ0 hδ1
  have hav_phase1 : ∀ s, 1 ≤ s → s ≤ 2 * M → (stAt s).av = {1} := by
    intro s hs1 hs2
    induction s with
    | zero => omega
    | succ s ih =>
      have hav_eq : (stAt (s + 1)).av =
          (updateValidationStep d 2 1 (expireState (2 * M) (s + 1) (stAt s)).1 (s + 1)).1.av := by
        change (runGuess d col cap (2 * M) 2 δ 1 (s + 1)).av = _
        rw [runGuess_succ]
        exact (updateCoresetStep_preserves_val d col cap δ 1 _ (s + 1)).1
      rw [hav_eq]
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · have hexp : (expireState (2 * M) 1 (stAt 0)).1.av = ∅ := by
          rw [show stAt 0 = GuessState.empty from runGuess_zero _ _ _ _ _ _ _,
            (expireState_fields (2 * M) 1 GuessState.empty).1]; simp
        have hEV : ¬ (@Finset.filter ℕ (fun v ↦ d 1 v ≤ 2 * 1)
            (fun _ ↦ Classical.propDecidable _)
            (expireState (2 * M) 1 (stAt 0)).1.av).Nonempty := by simp [hexp]
        obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_empty d 2 1 _ 1 hEV
        have hc : (insert 1 (expireState (2 * M) 1 (stAt 0)).1.av).card ≤ 2 := by simp [hexp]
        rw [hst2_eq, cleanup_noop_two _ hc]
        simp [hexp]
      · have hprev : (stAt s).av = {1} := ih hspos (by omega)
        have hexp_pt : expiredPoint (2 * M) (s + 1) = 0 := expiredPoint_eq_zero_of_le (by omega)
        have hexp : (expireState (2 * M) (s + 1) (stAt s)).1.av = {1} := by
          rw [(expireState_fields (2 * M) (s + 1) (stAt s)).1, hprev, hexp_pt]; simp
        have hd_le2 : d (s + 1) 1 ≤ 2 * 1 := by
          have := (hPair (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
          linarith
        have hEV : (@Finset.filter ℕ (fun v ↦ d (s + 1) v ≤ 2 * 1)
            (fun _ ↦ Classical.propDecidable _)
            (expireState (2 * M) (s + 1) (stAt s)).1.av).Nonempty :=
          ⟨1, Finset.mem_filter.mpr ⟨by simp [hexp], hd_le2⟩⟩
        obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_nonempty d 2 1 _ (s + 1) hEV
        rw [hst2_eq]; exact hexp
  have hav_phase2 : ∀ s, 2 * M + 1 ≤ s → s ≤ 3 * M + 1 → (stAt s).av = {2 * M + 1} := by
    intro s hs1 hs2
    induction s with
    | zero => omega
    | succ s ih =>
      have hav_eq : (stAt (s + 1)).av =
          (updateValidationStep d 2 1 (expireState (2 * M) (s + 1) (stAt s)).1 (s + 1)).1.av := by
        change (runGuess d col cap (2 * M) 2 δ 1 (s + 1)).av = _
        rw [runGuess_succ]
        exact (updateCoresetStep_preserves_val d col cap δ 1 _ (s + 1)).1
      rw [hav_eq]
      by_cases hs_eq : s = 2 * M
      · subst hs_eq
        have hprev : (stAt (2 * M)).av = {1} := hav_phase1 (2 * M) (by omega) le_rfl
        have hexp_pt : expiredPoint (2 * M) (2 * M + 1) = 1 := expiredPoint_add_left (2 * M) 1
        have hexp : (expireState (2 * M) (2 * M + 1) (stAt (2 * M))).1.av = ∅ := by
          rw [(expireState_fields (2 * M) (2 * M + 1) (stAt (2 * M))).1, hprev, hexp_pt]; simp
        have hEV : ¬ (@Finset.filter ℕ (fun v ↦ d (2 * M + 1) v ≤ 2 * 1)
            (fun _ ↦ Classical.propDecidable _)
            (expireState (2 * M) (2 * M + 1) (stAt (2 * M))).1.av).Nonempty := by simp [hexp]
        obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_empty d 2 1 _ (2 * M + 1) hEV
        have hc : (insert (2 * M + 1) (expireState (2 * M) (2 * M + 1)
            (stAt (2 * M))).1.av).card ≤ 2 := by simp [hexp]
        rw [hst2_eq, cleanup_noop_two _ hc]
        simp [hexp]
      · have hprev : (stAt s).av = {2 * M + 1} := ih (by omega) (by omega)
        have hexp_ne : expiredPoint (2 * M) (s + 1) ≠ 2 * M + 1 := by
          have := expiredPoint_le_of_le_add (n := 2 * M) (t := s + 1) (m := M + 1) (by omega)
          omega
        have hexp : (expireState (2 * M) (s + 1) (stAt s)).1.av = {2 * M + 1} := by
          rw [(expireState_fields (2 * M) (s + 1) (stAt s)).1, hprev]
          exact Finset.erase_eq_of_notMem (by simp [hexp_ne])
        have hd_le2 : d (s + 1) (2 * M + 1) ≤ 2 * 1 := by
          have := (hcc (s + 1) (2 * M + 1) (by omega) hs2 (by omega) (by omega)).1
          linarith
        have hEV : (@Finset.filter ℕ (fun v ↦ d (s + 1) v ≤ 2 * 1)
            (fun _ ↦ Classical.propDecidable _)
            (expireState (2 * M) (s + 1) (stAt s)).1.av).Nonempty :=
          ⟨2 * M + 1, Finset.mem_filter.mpr ⟨by simp [hexp], hd_le2⟩⟩
        obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_nonempty d 2 1 _ (s + 1) hEV
        rw [hst2_eq]; exact hexp
  intro s hs
  dsimp only
  have hcard1 : ((expireState (2 * M) (s + 1) (stAt s)).1.av).card ≤ 1 := by
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · rw [show stAt 0 = GuessState.empty from runGuess_zero _ _ _ _ _ _ _,
        (expireState_fields (2 * M) 1 GuessState.empty).1]; simp
    · rw [(expireState_fields (2 * M) (s + 1) (stAt s)).1]
      have hav1 : (stAt s).av.card ≤ 1 := by
        by_cases hle : s ≤ 2 * M
        · rw [hav_phase1 s hspos hle]; simp
        · rw [hav_phase2 s (by omega) (by omega)]; simp
      exact Finset.card_erase_le.trans hav1
  by_cases hEV : (@Finset.filter ℕ (fun v ↦ d (s + 1) v ≤ 2 * 1)
      (fun _ ↦ Classical.propDecidable _)
      (expireState (2 * M) (s + 1) (stAt s)).1.av).Nonempty
  · obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_nonempty d 2 1 _ (s + 1) hEV
    simp [hst2_eq]
  · obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_empty d 2 1 _ (s + 1) hEV
    have hcard_add : (insert (s + 1) (expireState (2 * M) (s + 1) (stAt s)).1.av).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by omega)
    rw [hst2_eq, cleanup_noop_two _ hcard_add]
    exact ⟨rfl, rfl, rfl⟩

private lemma counterStream_r_card_ge {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (counterStream M δ u) (counterStream M δ v)
    let col : ℕ → Fin 1 := fun _ ↦ 0
    let cap : Fin 1 → ℕ := fun _ ↦ 2
    M ≤ (runGuess d col cap (2 * M) 2 δ 1 (3 * M + 1)).r.card := by
  classical
  intro d col cap
  set stAt : ℕ → GuessState := fun s ↦ runGuess d col cap (2 * M) 2 δ 1 s
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self _
  have hsymm : ∀ x y, d x y = d y x := fun x y ↦ dist_comm _ _
  have hcap_pos : ∀ i : Fin 1, 0 < cap i := fun _ ↦ by decide
  have hn : 0 < 2 * M := by omega
  obtain ⟨h1a, h1c, haa, hca, _⟩ := counterStream_bounds hM hδ0 hδ1
  have hval_noop := counterStream_val_noop hM hδ0 hδ1
  -- Phase A (`s = 0 .. M + 1`)
  have hphaseA : ∀ s, s ≤ M + 1 →
      (stAt s).a = Finset.Icc 1 s ∧ (stAt s).r = Finset.Icc 1 s ∧
        ∀ a ∈ Finset.Icc 1 s, (stAt s).repsC a = {a} := by
    intro s hs
    induction s with
    | zero =>
      have h0 : stAt 0 = GuessState.empty := runGuess_zero d col cap (2 * M) 2 δ 1
      simp [h0]
    | succ s ih =>
      obtain ⟨ha_ih, hr_ih, hreps_ih⟩ := ih (by omega)
      have hnoop := hval_noop s (by omega)
      set st1 := (expireState (2 * M) (s + 1) (stAt s)).1
      set st2 := (updateValidationStep d 2 1 st1 (s + 1)).1
      have hexp0 : expiredPoint (2 * M) (s + 1) = 0 := expiredPoint_eq_zero_of_le (by omega)
      have hst2_a : st2.a = Finset.Icc 1 s := by
        rw [hnoop.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.1, ha_ih, hexp0]
        exact Finset.erase_eq_of_notMem (by simp)
      have hst2_r : st2.r = Finset.Icc 1 s := by
        rw [hnoop.2.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.2.1, hr_ih, hexp0]
        exact Finset.erase_eq_of_notMem (by simp)
      have hst2_reps : ∀ a ∈ Finset.Icc 1 s, st2.repsC a = {a} := by
        intro a ha
        have ha_ne0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
        rw [hnoop.2.2, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.2.2.2, hexp0]
        simp only [ha_ne0, ↓reduceIte, hreps_ih a ha]
        exact Finset.erase_eq_of_notMem (by simp [ha_ne0.symm])
      have hE_empty : ¬ (@Finset.filter ℕ (fun a ↦ d (s + 1) a ≤ δ * 1 / 2)
          (fun _ ↦ Classical.propDecidable _) st2.a).Nonempty := by
        rintro ⟨a, ha⟩
        obtain ⟨ha2, hda⟩ := Finset.mem_filter.mp ha
        rw [hst2_a, Finset.mem_Icc] at ha2
        have hgt : δ / 2 < d (s + 1) a := by
          by_cases ha_eq1 : a = 1
          · subst ha_eq1; rw [hsymm]; exact (h1a (s + 1) (by omega) hs).1
          · exact (haa (s + 1) a (by omega) hs (by omega) (by omega) (by omega)).1
        linarith
      obtain ⟨hst3_eq, _⟩ := updateCoresetStep_of_empty d col cap δ 1 st2 (s + 1) hE_empty
      have hIcc : insert (s + 1) (Finset.Icc 1 s) = Finset.Icc 1 (s + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hstep : stAt (s + 1) = (updateCoresetStep d col cap δ 1 st2 (s + 1)).1 :=
        runGuess_succ d col cap (2 * M) 2 δ 1 s
      refine ⟨?_, ?_, fun a ha ↦ ?_⟩
      · rw [hstep, hst3_eq]; exact hst2_a.symm ▸ hIcc
      · rw [hstep, hst3_eq]; exact hst2_r.symm ▸ hIcc
      · rw [hstep, hst3_eq]
        by_cases has : a = s + 1
        · subst has; simp
        · simp only [Function.update_of_ne has]
          exact hst2_reps a (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by
            have := (Finset.mem_Icc.mp ha).2; omega⟩)
  -- Phase B (`m = 0 .. M`)
  let Aset : Finset ℕ := Finset.Icc 2 (M + 1)
  have hAset_card : Aset.card = M := by simp [Aset]
  have hphaseB : ∀ m, m ≤ M →
      let s := M + 1 + m
      Aset ⊆ (stAt s).a ∧ (stAt s).a ⊆ insert 1 Aset ∧
      ((Aset.filter fun a ↦ ((stAt s).repsC a).card = 2).card = m) ∧
      (∀ a ∈ Aset, ((stAt s).repsC a).card = 1 ∨ ((stAt s).repsC a).card = 2) ∧
      (∀ a ∈ Aset, ((stAt s).repsC a).card = 2 →
        ∃ x ∈ (stAt s).r, M + 2 ≤ x ∧ phiAt d col cap (2 * M) 2 δ 1 x = a) := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨ha, _, hreps⟩ := hphaseA (M + 1) le_rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a h; rw [ha]; simp only [Aset, Finset.mem_Icc] at h ⊢; omega
      · intro a h; rw [ha, Finset.mem_Icc] at h
        simp only [Finset.mem_insert, Aset, Finset.mem_Icc]; omega
      · have hemp : (Aset.filter fun a ↦ ((stAt (M + 1)).repsC a).card = 2) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro ha
          have ha1 : a ∈ Finset.Icc 1 (M + 1) := by
            simp only [Aset, Finset.mem_Icc] at ha ⊢; omega
          rw [hreps a ha1]; simp
        simp [hemp]
      · intro a ha
        have ha1 : a ∈ Finset.Icc 1 (M + 1) := by
          simp only [Aset, Finset.mem_Icc] at ha ⊢; omega
        left; rw [hreps a ha1]; simp
      · intro a ha hc
        have ha1 : a ∈ Finset.Icc 1 (M + 1) := by
          simp only [Aset, Finset.mem_Icc] at ha ⊢; omega
        rw [hreps a ha1] at hc; simp at hc
    | succ m ih =>
      obtain ⟨hA_sub, hA_sup, hcnt, hsz, hex2⟩ := ih (by omega)
      set s := M + 1 + m
      have hstep : stAt (s + 1) = (updateCoresetStep d col cap δ 1
        (updateValidationStep d 2 1 (expireState (2 * M) (s + 1) (stAt s)).1 (s + 1)).1
        (s + 1)).1 := runGuess_succ d col cap (2 * M) 2 δ 1 s
      have hphi_eq := phiAt_succ d col cap (2 * M) 2 δ 1 s
      have hnoop := hval_noop s (by omega)
      have hinv := runGuess_invariant hself hsymm col cap hcap_pos hn 2 hδ0.le zero_le_one s
      set st1 := (expireState (2 * M) (s + 1) (stAt s)).1
      set st2 := (updateValidationStep d 2 1 st1 (s + 1)).1
      have hexp_le1 : expiredPoint (2 * M) (s + 1) ≤ 1 :=
        expiredPoint_le_of_le_add (by omega)
      have hA_sub2 : Aset ⊆ st2.a := by
        intro a ha
        have ha_ne : a ≠ expiredPoint (2 * M) (s + 1) := by
          have := (Finset.mem_Icc.mp ha).1; omega
        rw [hnoop.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.1]
        exact Finset.mem_erase.mpr ⟨ha_ne, hA_sub ha⟩
      have hA_sup2 : st2.a ⊆ insert 1 Aset := by
        intro a ha
        rw [hnoop.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.1] at ha
        exact hA_sup (Finset.erase_subset _ _ ha)
      have hreps2_eq : ∀ a ∈ Aset, st2.repsC a = (stAt s).repsC a := by
        intro a ha
        have ha_ne : a ≠ expiredPoint (2 * M) (s + 1) := by
          have := (Finset.mem_Icc.mp ha).1; omega
        rw [hnoop.2.2, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.2.2.2]
        simp only [ha_ne, ↓reduceIte]
        apply Finset.erase_eq_of_notMem
        intro hmem
        have hr_mem : expiredPoint (2 * M) (s + 1) ∈ (stAt s).r :=
          ((hinv.repsC_eq a (hA_sub ha) _).mp hmem).1
        have hphi_mem : phiAt d col cap (2 * M) 2 δ 1 (expiredPoint (2 * M) (s + 1)) = a :=
          ((hinv.repsC_eq a (hA_sub ha) _).mp hmem).2
        have hx_pos := pos_of_mem_window (hinv.r_sub hr_mem)
        have hsp := hinv.phi_spec (expiredPoint (2 * M) (s + 1)) hx_pos
          (mem_window_iff.mp (hinv.r_sub hr_mem)).2
        have ha_ge2 := (Finset.mem_Icc.mp ha).1
        omega
      have heSet_eq : (@Finset.filter ℕ (fun a ↦ d (s + 1) a ≤ δ * 1 / 2)
          (fun _ ↦ Classical.propDecidable _) st2.a) = Aset := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha2, hda⟩
          rcases Finset.mem_insert.mp (hA_sup2 ha2) with rfl | haA
          · have hgt := (h1c (s + 1) (by omega) (by omega)).1
            rw [hsymm] at hda; linarith
          · exact haA
        · intro haA
          refine ⟨hA_sub2 haA, ?_⟩
          have ha_bounds := Finset.mem_Icc.mp haA
          have hle := (hca (s + 1) a (by omega) (by omega) ha_bounds.1 ha_bounds.2).2
          linarith
      have hE : (@Finset.filter ℕ (fun a ↦ d (s + 1) a ≤ δ * 1 / 2)
          (fun _ ↦ Classical.propDecidable _) st2.a).Nonempty := by
        rw [heSet_eq]; exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨hphi_t1, hst3_a, _, hnoov⟩ :=
        updateCoresetStep_of_nonempty d col cap δ 1 st2 (s + 1) hE
      set aStar := pickMinColorAttractor col st2.repsC _ hE (col (s + 1))
      have haStar_spec := pickMinColorAttractor_spec col st2.repsC _ hE (col (s + 1))
      have haStar_A : aStar ∈ Aset := heSet_eq ▸ haStar_spec.1
      have hex_sz1 : ∃ b ∈ Aset, (st2.repsC b).card = 1 := by
        have hlt : (Aset.filter fun a ↦ ((stAt s).repsC a).card = 2).card < Aset.card := by
          rw [hcnt, hAset_card]; omega
        obtain ⟨b, hbA, hbnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hne2 : ((stAt s).repsC b).card ≠ 2 := fun h ↦
          hbnot (Finset.mem_filter.mpr ⟨hbA, h⟩)
        exact ⟨b, hbA, by rw [hreps2_eq b hbA]; exact (hsz b hbA).resolve_right hne2⟩
      obtain ⟨b0, hb0A, hb0_sz1⟩ := hex_sz1
      have hcol_all : ∀ S : Finset ℕ, (@Finset.filter ℕ (fun q ↦ col q = col (s + 1))
          (fun _ ↦ Classical.propDecidable _) S) = S := by intro S; ext q; simp [col]
      have haStar_le1 : (st2.repsC aStar).card ≤ 1 := by
        have hmin := haStar_spec.2 b0 (heSet_eq.symm ▸ hb0A)
        have hcol_a : ((st2.repsC aStar).filter fun q ↦ col q = col (s + 1)) = st2.repsC aStar := by
          ext q; simp [col]
        have hcol_b : ((st2.repsC b0).filter fun q ↦ col q = col (s + 1)) = st2.repsC b0 := by
          ext q; simp [col]
        rw [hcol_a, hcol_b] at hmin; omega
      have haStar_sz1 : (st2.repsC aStar).card = 1 := by
        rw [hreps2_eq aStar haStar_A] at haStar_le1 ⊢
        rcases hsz aStar haStar_A with h1 | h2 <;> omega
      have hs1_not : s + 1 ∉ st2.repsC aStar := by
        intro hmem
        rw [hreps2_eq aStar haStar_A] at hmem
        have hr_mem := ((hinv.repsC_eq aStar (hA_sub haStar_A) (s + 1)).mp hmem).1
        have := (mem_window_iff.mp (hinv.r_sub hr_mem)).2; omega
      have hnew_card : (insert (s + 1) (st2.repsC aStar)).card = 2 := by
        rw [Finset.card_insert_of_notMem hs1_not, haStar_sz1]
      have hno_ov : ¬ cap (col (s + 1)) < (@Finset.filter ℕ (fun q ↦ col q = col (s + 1))
          (fun _ ↦ Classical.propDecidable _) (insert (s + 1) (st2.repsC aStar))).card := by
        rw [hcol_all, hnew_card]; simp [cap]
      obtain ⟨hst3_r_raw, hst3_reps_raw⟩ := hnoov hno_ov
      have hst3_eq_a : (stAt (s + 1)).a = st2.a := by rw [hstep]; exact hst3_a
      have hst3_r_ins : (stAt (s + 1)).r = insert (s + 1) st2.r := by rw [hstep]; exact hst3_r_raw
      have hst3_reps_upd : (stAt (s + 1)).repsC =
          Function.update st2.repsC aStar (insert (s + 1) (st2.repsC aStar)) := by
        rw [hstep]; exact hst3_reps_raw
      have hphi_s1 : phiAt d col cap (2 * M) 2 δ 1 (s + 1) = aStar := hphi_eq.trans hphi_t1
      have hfilt_eq : (Aset.filter fun a ↦ ((stAt (s + 1)).repsC a).card = 2) =
          insert aStar (Aset.filter fun a ↦ ((stAt s).repsC a).card = 2) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨haA, hc2⟩
          by_cases ha : a = aStar
          · exact Or.inl ha
          · right
            rw [hst3_reps_upd, Function.update_of_ne ha, hreps2_eq a haA] at hc2
            exact ⟨haA, hc2⟩
        · rintro (rfl | ⟨haA, hc2⟩)
          · exact ⟨haStar_A, by rw [hst3_reps_upd, Function.update_self, hnew_card]⟩
          · refine ⟨haA, ?_⟩
            by_cases ha : a = aStar
            · subst ha; rw [hst3_reps_upd, Function.update_self, hnew_card]
            · rw [hst3_reps_upd, Function.update_of_ne ha, hreps2_eq a haA]; exact hc2
      have haStar_not_filt : aStar ∉ (Aset.filter fun a ↦ ((stAt s).repsC a).card = 2) := by
        intro hmem
        have hc2 := (Finset.mem_filter.mp hmem).2
        rw [← hreps2_eq aStar haStar_A] at hc2; omega
      have hs1_eq : M + 1 + (m + 1) = s + 1 := by omega
      dsimp only
      rw [hs1_eq]
      refine ⟨hst3_eq_a.symm ▸ hA_sub2, hst3_eq_a.symm ▸ hA_sup2, ?_, ?_, ?_⟩
      · rw [hfilt_eq, Finset.card_insert_of_notMem haStar_not_filt, hcnt]
      · intro a haA
        by_cases ha : a = aStar
        · subst ha; right; rw [hst3_reps_upd, Function.update_self, hnew_card]
        · rw [hst3_reps_upd, Function.update_of_ne ha, hreps2_eq a haA]; exact hsz a haA
      · intro a haA hc2
        by_cases ha : a = aStar
        · subst ha
          exact ⟨s + 1, by rw [hst3_r_ins]; exact Finset.mem_insert_self _ _, by omega, hphi_s1⟩
        · rw [hst3_reps_upd, Function.update_of_ne ha, hreps2_eq a haA] at hc2
          obtain ⟨x, hxr, hxge, hxphi⟩ := hex2 a haA hc2
          refine ⟨x, ?_, hxge, hxphi⟩
          rw [hst3_r_ins]
          refine Finset.mem_insert_of_mem ?_
          rw [hnoop.2.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.2.1]
          exact Finset.mem_erase.mpr ⟨by omega, hxr⟩
  -- Phase C (`m = 0 .. M`)
  have hphaseC : ∀ m, m ≤ M →
      ∀ a ∈ Aset, ∃ x ∈ (stAt (2 * M + 1 + m)).r, M + 2 ≤ x ∧
        phiAt d col cap (2 * M) 2 δ 1 x = a := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨_, _, hcnt, _, hex2⟩ := hphaseB M le_rfl
      intro a haA
      have hfilt_eq : (Aset.filter fun b ↦ ((stAt (M + 1 + M)).repsC b).card = 2) = Aset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcnt, hAset_card])
      have ha_sz2 : ((stAt (M + 1 + M)).repsC a).card = 2 := by
        have : a ∈ Aset.filter fun b ↦ ((stAt (M + 1 + M)).repsC b).card = 2 := hfilt_eq.symm ▸ haA
        exact (Finset.mem_filter.mp this).2
      have hts : 2 * M + 1 + 0 = M + 1 + M := by omega
      rw [hts]
      exact hex2 a haA ha_sz2
    | succ m ih =>
      have ih' := ih (by omega)
      set s := 2 * M + 1 + m
      have hstep : stAt (s + 1) = (updateCoresetStep d col cap δ 1
        (updateValidationStep d 2 1 (expireState (2 * M) (s + 1) (stAt s)).1 (s + 1)).1
        (s + 1)).1 := runGuess_succ d col cap (2 * M) 2 δ 1 s
      have hphi_eq := phiAt_succ d col cap (2 * M) 2 δ 1 s
      have hnoop := hval_noop s (by omega)
      have hinv := runGuess_invariant hself hsymm col cap hcap_pos hn 2 hδ0.le zero_le_one s
      set st1 := (expireState (2 * M) (s + 1) (stAt s)).1
      set st2 := (updateValidationStep d 2 1 st1 (s + 1)).1
      have hexp_le : expiredPoint (2 * M) (s + 1) ≤ M + 1 :=
        expiredPoint_le_of_le_add (by omega)
      have hkeep_r2 : ∀ x, x ∈ (stAt s).r → M + 2 ≤ x → x ∈ st2.r := by
        intro x hxr hxge
        rw [hnoop.2.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.2.1]
        exact Finset.mem_erase.mpr ⟨by omega, hxr⟩
      change ∀ a ∈ Aset, ∃ x ∈ (stAt (s + 1)).r, M + 2 ≤ x ∧ phiAt d col cap (2 * M) 2 δ 1 x = a
      intro a haA
      obtain ⟨x, hxr, hxge, hxphi⟩ := ih' a haA
      have hxr2 : x ∈ st2.r := hkeep_r2 x hxr hxge
      by_cases hE : (@Finset.filter ℕ (fun b ↦ d (s + 1) b ≤ δ * 1 / 2)
          (fun _ ↦ Classical.propDecidable _) st2.a).Nonempty
      · obtain ⟨hphi_t1, _, hov, hnoov⟩ :=
          updateCoresetStep_of_nonempty d col cap δ 1 st2 (s + 1) hE
        set aStar := pickMinColorAttractor col st2.repsC _ hE (col (s + 1))
        have hphi_s1 : phiAt d col cap (2 * M) 2 δ 1 (s + 1) = aStar := hphi_eq.trans hphi_t1
        set bucket := @Finset.filter ℕ (fun q ↦ col q = col (s + 1))
            (fun _ ↦ Classical.propDecidable _) (insert (s + 1) (st2.repsC aStar))
        by_cases hOv : cap (col (s + 1)) < bucket.card
        · obtain ⟨hr_er, _⟩ := hov hOv
          have hBpos : 0 < bucket.card := by omega
          set oRem := bucket.min' (Finset.card_pos.mp hBpos)
          by_cases ha_eq : a = aStar
          · subst ha_eq
            by_cases ho : oRem = s + 1
            · refine ⟨x, ?_, hxge, hxphi⟩
              rw [hstep, hr_er, ho]
              have hx_lt : x ≤ s := (mem_window_iff.mp (hinv.r_sub hxr)).2
              exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_of_mem hxr2⟩
            · refine ⟨s + 1, ?_, by omega, hphi_s1⟩
              rw [hstep, hr_er]
              exact Finset.mem_erase.mpr ⟨Ne.symm ho, Finset.mem_insert_self _ _⟩
          · refine ⟨x, ?_, hxge, hxphi⟩
            rw [hstep, hr_er]
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem hxr2⟩
            intro hEq
            have hmin_mem : oRem ∈ bucket := Finset.min'_mem bucket (Finset.card_pos.mp hBpos)
            have hx_new : x ∈ insert (s + 1) (st2.repsC aStar) :=
              hEq ▸ @Finset.filter_subset ℕ (fun q ↦ col q = col (s + 1))
                (fun _ ↦ Classical.propDecidable _) _ _ hmin_mem
            rcases Finset.mem_insert.mp hx_new with hxs | hx_reps
            · have := (mem_window_iff.mp (hinv.r_sub hxr)).2; omega
            · have haStar_mem : aStar ∈ st2.a :=
                (Finset.mem_filter.mp (pickMinColorAttractor_spec col st2.repsC _ hE _).1).1
              have hst2_a_sub : st2.a ⊆ (stAt s).a := by
                rw [hnoop.1, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.1]
                exact Finset.erase_subset _ _
              rw [hnoop.2.2, (expireState_fields (2 * M) (s + 1) (stAt s)).2.2.2.2.2] at hx_reps
              split_ifs at hx_reps with h1
              · simp at hx_reps
              · have hphi_eq' := ((hinv.repsC_eq aStar (hst2_a_sub haStar_mem) x).mp
                  (Finset.erase_subset _ _ hx_reps)).2
                exact ha_eq (hxphi.symm.trans hphi_eq')
        · obtain ⟨hr_ins, _⟩ := hnoov hOv
          exact ⟨x, by rw [hstep, hr_ins]; exact Finset.mem_insert_of_mem hxr2, hxge, hxphi⟩
      · obtain ⟨hst3_eq, _⟩ := updateCoresetStep_of_empty d col cap δ 1 st2 (s + 1) hE
        exact ⟨x, by rw [hstep, hst3_eq]; exact Finset.mem_insert_of_mem hxr2, hxge, hxphi⟩
  have hC := hphaseC M le_rfl
  have ht_eq : 2 * M + 1 + M = 3 * M + 1 := by omega
  rw [ht_eq] at hC
  have hsub : Aset ⊆ (stAt (3 * M + 1)).r.image (phiAt d col cap (2 * M) 2 δ 1) := by
    intro a haA
    obtain ⟨x, hxr, _, hxphi⟩ := hC a haA
    exact Finset.mem_image.mpr ⟨x, hxr, hxphi⟩
  calc
    M = Aset.card := hAset_card.symm
    _ ≤ ((stAt (3 * M + 1)).r.image (phiAt d col cap (2 * M) 2 δ 1)).card :=
      Finset.card_le_card hsub
    _ ≤ (stAt (3 * M + 1)).r.card := Finset.card_image_le

/-! ### Main counterexample theorem -/

/-- **Counterexample to the literal `D_{W_t}` statement of Theorem 2 (`thm:space`,
`main.tex:587-618`)**: for every `ε ∈ (0, 1)`, `β > 0`, `α ≥ 0`, and every claimed constant
`C : ℝ`, there exists an explicit strictly injective Euclidean stream (`k = 2`, 1 color of
capacity 2, exact aspect ratio `Δ = dmax / dmin` attained by stream pairs, and current-window
doubling dimension `D_{W_t} ≤ 2`) whose total working memory strictly exceeds
`C * k^2 * (log Δ / log (1 + β) + 3) * (c / ε)^{D_{W_t}}`. -/
theorem theorem_space_literal_counterexample {ε β α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hβ : 0 < β) (hα : 0 ≤ α) (C : ℝ) :
    let δ := ε / ((1 + β) * (1 + 2 * α))
    let c := 32 * (1 + β) * (1 + 2 * α)
    let col : ℕ → Fin 1 := fun _ ↦ 0
    let cap : Fin 1 → ℕ := fun _ ↦ 2
    ∃ (m n t : ℕ) (stream : ℕ → EuclideanSpace ℝ (Fin m)) (dmin dmax : ℝ),
      0 < n ∧ 0 < t ∧ 0 < dmin ∧ dmin ≤ dmax ∧
      (∀ u ∈ Finset.Icc 1 t, ∀ v ∈ Finset.Icc 1 t,
        dist (stream u) (stream v) ≤ dmax ∧
        (u ≠ v → dmin ≤ dist (stream u) (stream v))) ∧
      (∃ u ∈ Finset.Icc 1 t, ∃ v ∈ Finset.Icc 1 t, dist (stream u) (stream v) = dmin) ∧
      (∃ u ∈ Finset.Icc 1 t, ∃ v ∈ Finset.Icc 1 t, dist (stream u) (stream v) = dmax) ∧
      doublingDim (windowPoints stream n t) ≤ 2 ∧
      C * ((∑ i : Fin 1, cap i : ℕ) : ℝ) ^ 2 *
          (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
          (c / ε) ^ doublingDim (windowPoints stream n t) <
        (totalWorkingMemory (fun u v ↦ dist (stream u) (stream v))
          col cap n (∑ i : Fin 1, cap i) dmin dmax β δ t : ℝ) := by
  classical
  intro δ c col cap
  have hden : 0 < (1 + β) * (1 + 2 * α) := by nlinarith
  have hδ0 : 0 < δ := div_pos hε0 hden
  have hδ1 : δ < 1 := by
    have h1 : 1 < (1 + β) * (1 + 2 * α) := by nlinarith
    exact (div_lt_one hden).mpr (hε1.trans h1)
  have hratio : c / ε = 32 / δ := by simp only [δ, c]; field_simp
  have hlogβ : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
  have hbase_gt1 : (1 : ℝ) < c / ε := by rw [hratio, one_lt_div hδ0]; linarith
  let K : ℝ := max 0 C * 4 * (2 * Real.sqrt (40 / δ) / Real.log (1 + β) + 3) *
    (c / ε) ^ (2 : ℝ)
  have hK0 : 0 ≤ K := by positivity
  let M : ℕ := max 2 (Nat.ceil (K ^ 2) + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_real_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hM_real_pos : (0 : ℝ) < M := by linarith
  have hM_gt : K ^ 2 < (M : ℝ) := by
    have h1 : (Nat.ceil (K ^ 2) + 1 : ℕ) ≤ M := le_max_right _ _
    have h2 : K ^ 2 ≤ (Nat.ceil (K ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (K ^ 2) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  let stream := counterStream M δ
  let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
  let n : ℕ := 2 * M
  let t : ℕ := 3 * M + 1
  let dmin : ℝ := δ / (20 * (M : ℝ))
  let dmax : ℝ := 1 + δ / 10
  have hdmin_pos : 0 < dmin := by positivity
  have hdmin_lt1 : dmin < 1 := by
    have h20 : (1 : ℝ) < 20 * (M : ℝ) := by linarith
    exact (div_lt_one (by positivity)).mpr (hδ1.trans h20)
  have hdmax_gt1 : 1 < dmax := by simp only [dmax]; linarith
  have hdle : dmin ≤ dmax := by linarith
  obtain ⟨hPair, hdmin_att, hdmax_att⟩ := counterStream_pair_bounds hM2 hδ0 hδ1
  have hD_le2 : doublingDim (windowPoints stream n t) ≤ 2 := by
    refine doublingDim_le (hasDoublingDim_axis_two fun p hp ↦ ?_)
    obtain ⟨s, hsW, rfl⟩ := mem_windowPoints_iff.mp hp
    rw [mem_window_iff] at hsW
    exact ⟨(((s - (M + 1) : ℕ) : ℝ) / (2 * M : ℝ)) * ((1 / 10 : ℝ) * δ),
      counterStream_c δ (by omega) (by omega)⟩
  have h0_mem : (0 : ℤ) ∈ guessExponents dmin dmax β :=
    zero_mem_guessExponents hdmin_pos hdmin_lt1.le hdmax_gt1.le hβ
  have hM_le_mem : M ≤ totalWorkingMemory d col cap n 2 dmin dmax β δ t := by
    rw [totalWorkingMemory_eq_sum]
    have h1 : (runGuess d col cap n 2 δ (guessVal β 0) t).memSize ≤
        ∑ i ∈ guessExponents dmin dmax β,
          (runGuess d col cap n 2 δ (guessVal β i) t).memSize :=
      Finset.single_le_sum (f := fun i ↦ (runGuess d col cap n 2 δ (guessVal β i) t).memSize)
        (fun _ _ ↦ Nat.zero_le _) h0_mem
    rw [guessVal_zero] at h1
    have h2 : (runGuess d col cap n 2 δ 1 t).r.card ≤ (runGuess d col cap n 2 δ 1 t).memSize :=
      GuessState.card_r_le_memSize _
    exact ((counterStream_r_card_ge hM2 hδ0 hδ1).trans h2).trans h1
  have hk_eq : (∑ i : Fin 1, cap i : ℕ) = 2 := by simp [cap]
  refine ⟨M + 1, n, t, stream, dmin, dmax, by omega, by omega, hdmin_pos, hdle,
    hPair, hdmin_att, hdmax_att, hD_le2, ?_⟩
  rw [hk_eq]
  have hDelta_le : dmax / dmin ≤ 40 * (M : ℝ) / δ := by
    simp only [dmax, dmin]
    have h2 : 1 + δ / 10 ≤ 2 := by linarith
    have heq : 2 / (δ / (20 * (M : ℝ))) = 40 * (M : ℝ) / δ := by field_simp; ring
    rw [← heq]
    exact div_le_div_of_nonneg_right h2 hdmin_pos.le
  have hlog_le : Real.log (dmax / dmin) ≤ 2 * Real.sqrt (40 / δ) * Real.sqrt (M : ℝ) := by
    have hy_pos : 0 < 40 * (M : ℝ) / δ := by positivity
    have h1 : Real.log (dmax / dmin) ≤ Real.log (40 * (M : ℝ) / δ) :=
      Real.log_le_log (div_pos (by linarith) hdmin_pos) hDelta_le
    have hsq_pos : 0 < Real.sqrt (40 * (M : ℝ) / δ) := Real.sqrt_pos.mpr hy_pos
    have h2 : Real.log (40 * (M : ℝ) / δ) = 2 * Real.log (Real.sqrt (40 * (M : ℝ) / δ)) := by
      rw [Real.log_sqrt hy_pos.le]; ring
    have h3 : Real.log (Real.sqrt (40 * (M : ℝ) / δ)) ≤ Real.sqrt (40 * (M : ℝ) / δ) := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have h4 : Real.sqrt (40 * (M : ℝ) / δ) = Real.sqrt (40 / δ) * Real.sqrt (M : ℝ) := by
      rw [show 40 * (M : ℝ) / δ = (40 / δ) * (M : ℝ) by ring, Real.sqrt_mul (by positivity)]
    linarith
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt zero_le_one hM_real_pos.le]; norm_num; linarith
  have hbracket_le : Real.log (dmax / dmin) / Real.log (1 + β) + 3 ≤
      (2 * Real.sqrt (40 / δ) / Real.log (1 + β) + 3) * Real.sqrt (M : ℝ) := by
    have h1 : Real.log (dmax / dmin) / Real.log (1 + β) ≤
        (2 * Real.sqrt (40 / δ) / Real.log (1 + β)) * Real.sqrt (M : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hlog_le hlogβ.le
      have heq : 2 * Real.sqrt (40 / δ) * Real.sqrt (M : ℝ) / Real.log (1 + β) =
          (2 * Real.sqrt (40 / δ) / Real.log (1 + β)) * Real.sqrt (M : ℝ) := by ring
      linarith
    nlinarith
  have hpow_le : (c / ε) ^ doublingDim (windowPoints stream n t) ≤ (c / ε) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hD_le2
  have hRHS_nonneg : 0 ≤ ((2 : ℕ) : ℝ) ^ 2 *
      (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
      (c / ε) ^ doublingDim (windowPoints stream n t) := by
    have h1 : 0 ≤ Real.log (dmax / dmin) := Real.log_nonneg ((one_le_div hdmin_pos).mpr hdle)
    have h2 : 0 ≤ Real.log (dmax / dmin) / Real.log (1 + β) + 3 := by
      have := div_nonneg h1 hlogβ.le; linarith
    have h3 : 0 ≤ (c / ε) ^ doublingDim (windowPoints stream n t) :=
      Real.rpow_nonneg (by linarith) _
    positivity
  have hLHS_le : C * ((2 : ℕ) : ℝ) ^ 2 *
      (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
      (c / ε) ^ doublingDim (windowPoints stream n t) ≤ K * Real.sqrt (M : ℝ) := by
    have hC_le : C ≤ max 0 C := le_max_right 0 C
    have hstep1 : C * (((2 : ℕ) : ℝ) ^ 2 *
        (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
        (c / ε) ^ doublingDim (windowPoints stream n t)) ≤
        max 0 C * (((2 : ℕ) : ℝ) ^ 2 *
        (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
        (c / ε) ^ doublingDim (windowPoints stream n t)) :=
      mul_le_mul_of_nonneg_right hC_le hRHS_nonneg
    have hbr0 : 0 ≤ Real.log (dmax / dmin) / Real.log (1 + β) + 3 := by
      have h1 : 0 ≤ Real.log (dmax / dmin) := Real.log_nonneg ((one_le_div hdmin_pos).mpr hdle)
      linarith [div_nonneg h1 hlogβ.le]
    have hstep2 : (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
        (c / ε) ^ doublingDim (windowPoints stream n t) ≤
        ((2 * Real.sqrt (40 / δ) / Real.log (1 + β) + 3) * Real.sqrt (M : ℝ)) *
          (c / ε) ^ (2 : ℝ) :=
      mul_le_mul hbracket_le hpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
    have hstep3 : max 0 C * 4 *
        ((Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
          (c / ε) ^ doublingDim (windowPoints stream n t)) ≤
        K * Real.sqrt (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ max 0 C * 4)
      have hK_eq : max 0 C * 4 * (((2 * Real.sqrt (40 / δ) / Real.log (1 + β) + 3) *
          Real.sqrt (M : ℝ)) * (c / ε) ^ (2 : ℝ)) = K * Real.sqrt (M : ℝ) := by
        simp only [K]; ring
      linarith
    have hcast2 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
    rw [hcast2] at hstep1 ⊢
    linarith
  have hK_lt_sqrt : K < Real.sqrt (M : ℝ) := (Real.lt_sqrt hK0).mpr hM_gt
  have hKsqrt_lt_M : K * Real.sqrt (M : ℝ) < (M : ℝ) := by
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_real_pos.le
    have hpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_real_pos
    nlinarith
  have hM_cast : (M : ℝ) ≤ (totalWorkingMemory d col cap n 2 dmin dmax β δ t : ℝ) := by
    exact_mod_cast hM_le_mem
  linarith

end Papers.arxiv_2503_05260
