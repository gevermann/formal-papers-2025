module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import Papers.arxiv_2510_26410.Defs
public import Papers.arxiv_2510_26410.MultipartiteDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Motzkin–Straus Rigidity and Local-Clique Weighted Extensions (`arXiv:2510.26410`)

Formalizes the Motzkin–Straus equality characterization (`prop:MS-equality`) and the weighted /
local-clique Motzkin–Straus inequalities and equality characterizations
(`lem:pre-for-weighted-MS`, `lem:generalized-MS-inequality`, `coro:weighted-MS-inequality`) from
Section 3 of Liu and Ning, *A new spectral Turán theorem for weighted graphs and consequences*
(`arXiv:2510.26410`).

## Main declarations

- `Papers.arxiv_2510_26410.ms_equality_iff`: unweighted Motzkin–Straus equality
  characterization on the standard simplex (`prop:MS-equality`).
- `Papers.arxiv_2510_26410.exists_max_simplex_quad`,
  `Papers.arxiv_2510_26410.exists_min_supp_max_simplex_quad`: attainment of the maximum and
  existence of a minimal-support maximizer of `x ↦ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x)` on the
  standard simplex.
- `Papers.arxiv_2510_26410.pre_weighted_ms_eq`,
  `Papers.arxiv_2510_26410.pre_weighted_ms_isClique`: KKT stationarity on positive support
  and clique rigidity for minimal-support maximizers (`lem:pre-for-weighted-MS`).
- `Papers.arxiv_2510_26410.generalized_ms_ineq`,
  `Papers.arxiv_2510_26410.generalized_ms_eq_iff`: vertex-clique weighted Motzkin–Straus
  inequality (holding unconditionally for all finite graphs, strictly generalizing Lemma 3.2) and
  its repaired equality characterization (`lem:generalized-MS-inequality`).
- `Papers.arxiv_2510_26410.weighted_ms_ineq`,
  `Papers.arxiv_2510_26410.weighted_ms_sum_eq`,
  `Papers.arxiv_2510_26410.weighted_ms_sum_le`,
  `Papers.arxiv_2510_26410.weighted_ms_eq_iff`: edge-clique weighted Motzkin–Straus
  inequality and its repaired equality characterization (`coro:weighted-MS-inequality`).

## Source correspondence

Corresponds to Proposition 3.1 (`prop:MS-equality`), Lemma 3.1 (`lem:pre-for-weighted-MS`),
Lemma 3.2 (`lem:generalized-MS-inequality`), and Corollary 3.1 (`coro:weighted-MS-inequality`) in
Section 3 of `arXiv:2510.26410`.

## Formalization Notes

Lemma 3.2 (`lem:generalized-MS-inequality`) and Corollary 3.1 (`coro:weighted-MS-inequality`) in
`arXiv:2510.26410` assert that equality forces a complete `ω(G)`-partite graph on `supp(x)`,
and the proof of Corollary 3.1 claims `cl(uv) ≤ min{cl(u), cl(v)}` yields Corollary 3.1 directly
from Lemma 3.2. The true equality condition is existence of `r ≥ 2` and a complete `r`-partite
partition of `supp(x)` with balanced part masses `1 / r` and local clique numbers equal to `r` on
`supp(x)`; `weighted_ms_ineq` and `weighted_ms_eq_iff` are proved directly without the invalid
monotonicity step. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix

section Helpers

private lemma continuous_sum_finset {α β X : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] [TopologicalSpace X]
    (s : Finset α) (f : α → X → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonempty_of_isSimplexVec {V : Type*} [Fintype V] {x : V → ℝ}
    (hx : IsSimplexVec x) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : ∑ v : V, x v = 0 := Finset.sum_eq_zero fun v _ ↦ False.elim (hempty.false v)
  linarith [hx.2]

private lemma supp_props_of_isSimplexVec {V : Type*} [Fintype V] {y : V → ℝ}
    (hy : IsSimplexVec y) [DecidablePred (0 < y ·)] :
    let S := Finset.univ.filter (0 < y ·)
    (∀ v, v ∉ S → y v = 0) ∧ (∑ v ∈ S, y v = 1) ∧ S.Nonempty := by
  intro S
  have hzero : ∀ v, v ∉ S → y v = 0 := fun v hv ↦
    le_antisymm (le_of_not_gt fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩))
      (hy.1 v)
  have hsumS : ∑ v ∈ S, y v = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hzero v hv, hy.2]
  exact ⟨hzero, hsumS, Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hsumS⟩

private lemma ratio_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha1 : (a : ℝ) - 1 ≠ 0 := by linarith
  have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have hdecomp : ∀ t : ℝ, t - 1 ≠ 0 → t / (t - 1) = 1 + 1 / (t - 1) := fun t ht ↦ by
    field_simp [ht]; ring
  rw [hdecomp a ha1, hdecomp b hb1]
  linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < a - 1)
    (by linarith : (a : ℝ) - 1 ≤ b - 1)]

private lemma eq_of_ratio_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (heq : (a : ℝ) / ((a : ℝ) - 1) = (b : ℝ) / ((b : ℝ) - 1)) : a = b := by
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have ha1 : (a : ℝ) - 1 ≠ 0 := by linarith
  have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
  field_simp [ha1, hb1] at heq
  exact Nat.cast_injective (by linarith : (a : ℝ) = b)

private lemma sum_sub_sq_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    2 * ((#s : ℝ) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, g i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 := by
  have hexp : ∀ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
      (#s : ℝ) * g i ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, g j ^ 2 := fun i _ ↦ by
    have hc : ∑ j ∈ s, (g i - g j) ^ 2 = ∑ j ∈ s, ((g i ^ 2 - 2 * g i * g j) + g j ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hmul : (∑ x ∈ s, 2 * g x * ∑ j ∈ s, g j) = 2 * (∑ i ∈ s, g i) * ∑ j ∈ s, g j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]; ring

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sub_sq_eq s g]

private lemma sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 = (#s : ℝ) * (∑ i ∈ s, g i ^ 2) ↔ ∀ i ∈ s, ∀ j ∈ s, g i = g j := by
  have hid := sum_sub_sq_eq s g
  refine ⟨fun heq i hi j hj ↦ ?_, fun hconst ↦ ?_⟩
  · have hz : ∑ a ∈ s, ∑ b ∈ s, (g a - g b) ^ 2 = 0 := by linarith
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (g a - g b)).mp hz i hi
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (g i - g b)).mp ha j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
  · have hz : ∑ a ∈ s, ∑ b ∈ s, (g a - g b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hconst a ha b hb]
    linarith

private lemma isSymm_hadamard_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW : W.IsSymm) : (W ⊙ G.adjMatrix ℝ).IsSymm := by
  ext u v
  have hWuv : W v u = W u v := (hW.apply v u).symm
  simp only [Matrix.transpose_apply, Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : G.Adj u v
  · simp [hadj, hadj.symm, hWuv]
  · simp [hadj, show ¬ G.Adj v u from (hadj ·.symm)]

private lemma quad_shift_identity {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (hdiag : ∀ v, M v v = 0)
    (x : V → ℝ) (u w : V) (t : ℝ) :
    let d : V → ℝ := Pi.single u 1 - Pi.single w 1
    (x + t • d) ⬝ᵥ (M *ᵥ (x + t • d)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * t * ((M *ᵥ x) u - (M *ᵥ x) w) - 2 * t ^ 2 * M u w := by
  intro d
  have hd_dot : ∀ z : V → ℝ, d ⬝ᵥ z = z u - z w := fun z ↦ by simp [d, sub_dotProduct]
  have hxd : x ⬝ᵥ (M *ᵥ d) = (M *ᵥ x) u - (M *ᵥ x) w := by rw [hM.dotProduct_mulVec_comm, hd_dot]
  have hdd : d ⬝ᵥ (M *ᵥ d) = -2 * M u w := by
    have hdu : (M *ᵥ d) u = M u u - M u w := by
      simp [d, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    have hdw : (M *ᵥ d) w = M w u - M w w := by
      simp [d, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    rw [hd_dot, hdu, hdw, hdiag u, hdiag w, (hM.apply w u).symm]; ring
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
  rw [hxd, hd_dot (M *ᵥ x), hdd]; ring

private lemma simplex_mass_transfer_hadamard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {y : V → ℝ} (hy : IsSimplexVec y) {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hya : 0 < y a) (hyb : 0 < y b) :
    let M := W ⊙ G.adjMatrix ℝ
    ∃ y' : V → ℝ, (∀ v, y' v = if v = a then y a + y b else if v = b then 0 else y v) ∧
      IsSimplexVec y' ∧ (∀ v, 0 < y' v ↔ v ≠ b ∧ 0 < y v) ∧
      y' ⬝ᵥ (M *ᵥ y') = y ⬝ᵥ (M *ᵥ y) + 2 * y b * ((M *ᵥ y) a - (M *ᵥ y) b) ∧
      (M *ᵥ y') b = (M *ᵥ y) b := by
  intro M
  have hM : M.IsSymm := isSymm_hadamard_adjMatrix G hW
  have hdiag : ∀ v, M v v = 0 := fun v ↦ by simp [M]
  let d : V → ℝ := Pi.single a 1 - Pi.single b 1
  let y' : V → ℝ := y + y b • d
  have hy'_apply : ∀ v, y' v = if v = a then y a + y b else if v = b then 0 else y v := fun v ↦ by
    by_cases hva : v = a; · subst hva; simp [y', d, hab]
    by_cases hvb : v = b; · subst hvb; simp [y', d, hva]
    simp [y', d, hva, hvb]
  have hy'_sum : ∑ v : V, y' v = 1 := by
    have hd_sum : ∑ v : V, d v = 0 := by simp [d]
    simp [y', Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hy.2]
  have hpos_iff : ∀ v, 0 < y' v ↔ v ≠ b ∧ 0 < y v := fun v ↦ by
    rw [hy'_apply]; by_cases hva : v = a; · subst hva; simp [hab, hya, add_pos hya hyb]
    by_cases hvb : v = b <;> simp_all
  have hquad : y' ⬝ᵥ (M *ᵥ y') =
      y ⬝ᵥ (M *ᵥ y) + 2 * y b * ((M *ᵥ y) a - (M *ᵥ y) b) := by
    have hid := quad_shift_identity hM hdiag y a b (y b)
    have hMab : M a b = 0 := by simp [M, hnadj]
    change (y + y b • d) ⬝ᵥ (M *ᵥ (y + y b • d)) = _; rw [hid, hMab]; ring
  have hMb : (M *ᵥ y') b = (M *ᵥ y) b := by
    have hMd_b : (M *ᵥ d) b = 0 := by
      have hba : M b a = 0 := by simp [M, show ¬ G.Adj b a from (hnadj ·.symm)]
      have hbb : M b b = 0 := hdiag b
      simp [d, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, Finset.sum_ite_eq', hba, hbb]
    rw [show y' = y + y b • d from rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, hMd_b, smul_zero, add_zero]
  exact ⟨y', hy'_apply, ⟨fun v ↦ by rw [hy'_apply]; split_ifs <;> linarith [hy.1 v], hy'_sum⟩,
    hpos_iff, hquad, hMb⟩

private lemma quad_adjMatrix_eq_one_sub_sum_sq_of_isClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {S : Finset V}
    (hsupp : ∀ v, v ∉ S → x v = 0) (hsumS : ∑ v ∈ S, x v = 1)
    (hcliq : G.IsClique (S : Set V)) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 1 - ∑ v ∈ S, x v ^ 2 := by
  classical
  have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v * x u * x v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [hsupp u hu]]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by
      simp [hsupp v hv]]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner : ∀ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v * x u * x v = x u * (1 - x u) := fun u hu ↦ by
    have hterm : ∀ v ∈ S, G.adjMatrix ℝ u v * x u * x v =
        x u * x v - if v = u then x u * x u else 0 := fun v hv ↦ by
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [SimpleGraph.adjMatrix_apply, hcliq hu hv (Ne.symm hvu), hvu]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumS]
    simp [hu]; ring
  rw [hdot, Finset.sum_congr rfl hinner,
    show ∑ u ∈ S, x u * (1 - x u) = (∑ u ∈ S, x u) - ∑ u ∈ S, x u ^ 2 from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsumS]

private lemma quad_eq_one_of_constant_weight_partition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Matrix V V ℝ} {r : ℕ} (hr : 2 ≤ r)
    {x : V → ℝ} (hx : IsSimplexVec x) {P : Fin r → Finset V}
    (hP : IsCompleteMultipartiteOn G {v | 0 < x v} P)
    (hpart : ∀ i, ∑ v ∈ P i, x v = 1 / (r : ℝ))
    (hWconst : ∀ u v, 0 < x u → 0 < x v → G.Adj u v → W u v = (r : ℝ) / ((r : ℝ) - 1)) :
    x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) = 1 := by
  classical
  rcases (isCompleteMultipartiteOn_iff G {v | 0 < x v} P).mp hP with
    ⟨_, hdisj, hsupp, hindep, hcomp⟩
  let U : Finset V := Finset.univ.biUnion P
  have hU_coe : (U : Set V) = {v : V | 0 < x v} := by simpa [U, Finset.coe_biUnion] using hsupp
  have hzero : ∀ v, v ∉ U → x v = 0 := fun v hv ↦
    le_antisymm (le_of_not_gt fun hm ↦ hv (Finset.mem_coe.mp (hU_coe.symm ▸ hm))) (hx.1 v)
  have hpos_mem : ∀ {i : Fin r} {v : V}, v ∈ P i → 0 < x v := fun {i v} hv ↦
    Set.ext_iff.mp hsupp v |>.mp (Set.mem_iUnion.mpr ⟨i, hv⟩)
  have hdot : x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ u ∈ P i, ∑ v ∈ P j,
        (W ⊙ G.adjMatrix ℝ) u v * x u * x v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ U) fun u _ hu ↦ by simp [hzero u hu]]
    have h1 : ∀ u ∈ U, x u * (∑ v : V, (W ⊙ G.adjMatrix ℝ) u v * x v) =
        ∑ j : Fin r, ∑ v ∈ P j, (W ⊙ G.adjMatrix ℝ) u v * x u * x v := fun u _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ U) fun v _ hv ↦ by
        simp [hzero v hv], Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  let c : ℝ := (r : ℝ) / ((r : ℝ) - 1)
  have hij_val : ∀ i j : Fin r,
      (∑ u ∈ P i, ∑ v ∈ P j, (W ⊙ G.adjMatrix ℝ) u v * x u * x v) =
        if i = j then 0 else c * (1 / (r : ℝ)) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
      by_cases huv : u = v; · subst huv; simp
      simp [hindep i hu hv huv]
    · simp only [hij, ↓reduceIte]
      have h1 : ∀ u ∈ P i,
          ∑ v ∈ P j, (W ⊙ G.adjMatrix ℝ) u v * x u * x v = c * x u * ∑ v ∈ P j, x v :=
        fun u hu ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj : G.Adj u v := hcomp hij hu hv
          simp only [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte,
            mul_one, hWconst u v (hpos_mem hu) (hpos_mem hv) hadj]
          rfl
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hpart j]
      have hc_sum : ∑ u ∈ P i, c * x u = c * (1 / (r : ℝ)) := by
        rw [← Finset.mul_sum, hpart i]
      rw [hc_sum]; ring
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr_sub : (r : ℝ) - 1 ≠ 0 := by linarith
  have hsum_i : ∀ i : Fin r,
      (∑ j : Fin r, ∑ u ∈ P i, ∑ v ∈ P j, (W ⊙ G.adjMatrix ℝ) u v * x u * x v) =
        ((r : ℝ) - 1) * (c * (1 / (r : ℝ)) ^ 2) := fun i ↦ by
    simp only [hij_val, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ ↦ c * (1 / (r : ℝ)) ^ 2) fun j hj ↦ by
      simp [(Finset.ne_of_mem_erase hj).symm], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hdot]; simp only [hsum_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, c]; field_simp [hr_pos.ne', hr_sub]

end Helpers

/-! ### 1. Unweighted Motzkin–Straus Equality Characterization (`prop:MS-equality`) -/

section MotzkinStrausEquality

/-- **Motzkin–Straus equality characterization (`prop:MS-equality`)**: for a finite graph `G`
and a simplex vector `x ∈ Δ^{n-1}`, `xᵀ A(G) x = 1 - 1 / ω(G)` holds iff the induced subgraph on
`supp(x)` is complete `ω(G)`-partite with each part having total mass `1 / ω(G)`. -/
theorem ms_equality_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsSimplexVec x) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 1 - 1 / (G.cliqueNum : ℝ) ↔
      ∃ P : Fin G.cliqueNum → Finset V,
        IsCompleteMultipartiteOn G {v | 0 < x v} P ∧
        ∀ i, ∑ v ∈ P i, x v = 1 / (G.cliqueNum : ℝ) := by
  have ⟨v₀⟩ := nonempty_of_isSimplexVec hx
  have h1 : 1 ≤ G.cliqueNum :=
    (G.one_le_vertexCliqueNum v₀).trans (G.vertexCliqueNum_le_cliqueNum v₀)
  have hcf : G.CliqueFree (G.cliqueNum + 1) := fun s hs ↦ by
    have hle := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at hle; omega
  rw [hcf.dotProduct_adjMatrix_mulVec_eq_iff_of_sum_eq_one h1 hx.1 hx.2]
  constructor
  · rintro ⟨P, hne, hdisj, hsupp, hindep, hcomp, hpart⟩
    exact ⟨P, (isCompleteMultipartiteOn_iff G {v | 0 < x v} P).mpr
      ⟨hne, hdisj, hsupp, hindep, hcomp⟩, hpart⟩
  · rintro ⟨P, hP, hpart⟩
    rcases (isCompleteMultipartiteOn_iff G {v | 0 < x v} P).mp hP with
      ⟨hne, hdisj, hsupp, hindep, hcomp⟩
    exact ⟨P, hne, hdisj, hsupp, hindep, hcomp, hpart⟩

end MotzkinStrausEquality

/-! ### 2. Simplex Maximization and Lemma 3.1 (`lem:pre-for-weighted-MS`) -/

section WeightedSimplexMax

/-- Existence of a maximizer of the Hadamard-weighted adjacency quadratic form
`x ↦ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x)` over the standard probability simplex `Δ^{n-1}`. -/
theorem exists_max_simplex_quad {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Matrix V V ℝ) :
    ∃ z : V → ℝ, IsSimplexVec z ∧
      ∀ x : V → ℝ, IsSimplexVec x →
        x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) := by
  classical
  let f : (V → ℝ) → ℝ := fun x ↦ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x)
  have hf_cont : Continuous f := by
    simp only [f, dotProduct, Matrix.mulVec]
    refine continuous_sum_finset Finset.univ _ fun u _ ↦
      (continuous_apply u).mul (continuous_sum_finset Finset.univ _ fun v _ ↦
        continuous_const.mul (continuous_apply v))
  let S : Set (V → ℝ) := {x | IsSimplexVec x}
  have hS_closed : IsClosed S := by
    have heq : S = (⋂ v : V, {x : V → ℝ | 0 ≤ x v}) ∩ {x : V → ℝ | ∑ v : V, x v = 1} := by
      ext x; simp [S]
    rw [heq]
    exact (isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (continuous_sum_finset Finset.univ _ fun v _ ↦ continuous_apply v)
        continuous_const)
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : V ↦ Set.Icc (0 : ℝ) 1) := fun x hx v _ ↦
    ⟨hx.1 v, (Finset.single_le_sum (fun u _ ↦ hx.1 u) (Finset.mem_univ v)).trans_eq hx.2⟩
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS_ne : S.Nonempty := ⟨Pi.single v₀ 1, fun v ↦ by
    by_cases hv : v = v₀ <;> simp [hv], by simp⟩
  obtain ⟨z, hz_mem, hz_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
  exact ⟨z, hz_mem, fun x hx ↦ hz_max hx⟩

/-- Existence of a maximizer of `x ↦ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x)` over `Δ^{n-1}` with
minimal support cardinality `Nat.card {v : V // 0 < z v}`. -/
theorem exists_min_supp_max_simplex_quad {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℝ) :
    ∃ z : V → ℝ, IsSimplexVec z ∧
      (∀ x : V → ℝ, IsSimplexVec x →
        x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z)) ∧
      ∀ x : V → ℝ, IsSimplexVec x →
        (∀ y : V → ℝ, IsSimplexVec y →
          y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) ≤ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x)) →
        Nat.card {v : V // 0 < z v} ≤ Nat.card {v : V // 0 < x v} := by
  let S_max : Set ℕ :=
    {k : ℕ | ∃ z : V → ℝ, IsSimplexVec z ∧
      (∀ x : V → ℝ, IsSimplexVec x →
        x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z)) ∧
      Nat.card {v : V // 0 < z v} = k}
  obtain ⟨z₀, hz₀_simp, hz₀_max⟩ := exists_max_simplex_quad G W
  have hne : S_max.Nonempty := ⟨Nat.card {v : V // 0 < z₀ v}, z₀, hz₀_simp, hz₀_max, rfl⟩
  obtain ⟨z, hz_simp, hz_max, hz_card⟩ := Nat.sInf_mem hne
  refine ⟨z, hz_simp, hz_max, fun x hx_simp hx_max ↦ ?_⟩
  rw [hz_card]; exact Nat.sInf_le ⟨x, hx_simp, hx_max, rfl⟩

/-- **Weighted Motzkin–Straus stationarity** (`lem:pre-for-weighted-MS`): if `W` is symmetric and
`x ∈ Δ^{n-1}` maximizes `z ↦ z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z)` over `Δ^{n-1}`, then
`((W ⊙ G.adjMatrix ℝ) *ᵥ x) i` is constant across all `i ∈ supp(x)`. -/
theorem pre_weighted_ms_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW : W.IsSymm) {x : V → ℝ} (hx : IsSimplexVec x)
    (hmax : ∀ z : V → ℝ, IsSimplexVec z →
      z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) ≤ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x))
    {i j : V} (hi : 0 < x i) (hj : 0 < x j) :
    ((W ⊙ G.adjMatrix ℝ) *ᵥ x) i = ((W ⊙ G.adjMatrix ℝ) *ᵥ x) j := by
  classical
  let M := W ⊙ G.adjMatrix ℝ
  have hM : M.IsSymm := isSymm_hadamard_adjMatrix G hW
  have hdiag : ∀ v, M v v = 0 := fun v ↦ by simp [M]
  have hle : ∀ a b : V, 0 < x a → 0 < x b → (M *ᵥ x) a ≤ (M *ᵥ x) b := by
    intro a b _ hxb
    by_cases hab : a = b; · subst hab; exact le_rfl
    by_contra! hgt
    let δ : ℝ := (M *ᵥ x) a - (M *ᵥ x) b; have hδ : 0 < δ := sub_pos.mpr hgt
    let denom : ℝ := 2 * (|M a b| + 1); have hdenom_pos : 0 < denom := by positivity
    let t : ℝ := min (x b) (δ / denom)
    have ht_pos : 0 < t := lt_min hxb (div_pos hδ hdenom_pos)
    let d : V → ℝ := Pi.single a 1 - Pi.single b 1; let y : V → ℝ := x + t • d
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ by
      have ht_xb : t ≤ x b := min_le_left _ _
      by_cases hva : v = a; · subst hva; simp [y, d, hab]; linarith [hx.1 v]
      by_cases hvb : v = b; · subst hvb; simp [y, d, hva]; linarith [ht_xb]
      simp [y, d, hva, hvb, hx.1 v]
    have hy_sum : ∑ v : V, y v = 1 := by
      have hd_sum : ∑ v : V, d v = 0 := by simp [d]
      simp [y, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        hd_sum, hx.2]
    have hupper := hmax y ⟨hy_nn, hy_sum⟩
    have hid := quad_shift_identity hM hdiag x a b t
    change (x + t • d) ⬝ᵥ (M *ᵥ (x + t • d)) ≤ x ⬝ᵥ (M *ᵥ x) at hupper
    have hMab_le : t * M a b ≤ δ / 2 := by
      have h1 : t * M a b ≤ t * |M a b| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
      have h2 : t * |M a b| ≤ (δ / denom) * |M a b| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      have h3 : (δ / denom) * |M a b| ≤ δ / 2 := by
        have : |M a b| / denom ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hdenom_pos (by norm_num)]; dsimp only [denom]; linarith
        calc (δ / denom) * |M a b| = δ * (|M a b| / denom) := by ring
          _ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left this hδ.le
          _ = δ / 2 := by ring
      linarith
    have hpos_inc : 0 < 2 * t * δ - 2 * t ^ 2 * M a b := by
      rw [show 2 * t * δ - 2 * t ^ 2 * M a b = 2 * t * (δ - t * M a b) by ring]
      exact mul_pos (by linarith) (by linarith)
    rw [hid] at hupper; linarith
  exact le_antisymm (hle i j hi hj) (hle j i hj hi)

/-- **Weighted Motzkin–Straus clique support** (`lem:pre-for-weighted-MS`): if `W` is symmetric
and `x ∈ Δ^{n-1}` is a maximizer of `z ↦ z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z)` over `Δ^{n-1}` with
minimal support cardinality, then `{v : V | 0 < x v}` is a clique of `G`. -/
theorem pre_weighted_ms_isClique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW : W.IsSymm) {x : V → ℝ} (hx : IsSimplexVec x)
    (hmax : ∀ z : V → ℝ, IsSimplexVec z →
      z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) ≤ x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x))
    (hmin : ∀ z : V → ℝ, IsSimplexVec z →
      (∀ y : V → ℝ, IsSimplexVec y →
        y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) ≤ z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z)) →
      Nat.card {v : V // 0 < x v} ≤ Nat.card {v : V // 0 < z v}) :
    G.IsClique {v : V | 0 < x v} := by
  classical
  intro i hi j hj hij
  by_contra hnadj
  have heq_mul := pre_weighted_ms_eq hW hx hmax hi hj
  obtain ⟨y, _, hy_simp, hpos_iff, hquad_eq, _⟩ :=
    simplex_mass_transfer_hadamard G hW hx hij hnadj hi hj
  have hy_quad : y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) = x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) := by
    rw [hquad_eq, heq_mul]; ring
  have hy_max : ∀ z : V → ℝ, IsSimplexVec z →
      z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) ≤ y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) := fun z hz ↦
    (hmax z hz).trans_eq hy_quad.symm
  have hsub : Finset.univ.filter (0 < y ·) = (Finset.univ.filter (0 < x ·)).erase j := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hpos_iff v]
  have hj_mem : j ∈ Finset.univ.filter (0 < x ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hlt : #(Finset.univ.filter (0 < y ·)) < #(Finset.univ.filter (0 < x ·)) := by
    rw [hsub, Finset.card_erase_of_mem hj_mem]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨j, hj_mem⟩) zero_lt_one
  have hle_card := hmin y hy_simp hy_max
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype] at hle_card
  omega

end WeightedSimplexMax

/-! ### 3. Shared Inductive-Step Helpers for Local-Clique Rigidity -/

section SharedRigidity

private lemma kkt_eq_one_of_simplex_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hle : ∀ z : V → ℝ, IsSimplexVec z → z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) ≤ 1)
    {y : V → ℝ} (hy : IsSimplexVec y) (heq : y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) = 1)
    {v : V} (hv : 0 < y v) :
    ((W ⊙ G.adjMatrix ℝ) *ᵥ y) v = 1 := by
  classical
  let M := W ⊙ G.adjMatrix ℝ
  have hmax : ∀ z : V → ℝ, IsSimplexVec z → z ⬝ᵥ (M *ᵥ z) ≤ y ⬝ᵥ (M *ᵥ y) := fun z hz ↦
    (hle z hz).trans_eq heq.symm
  obtain ⟨hzero, hsumS, _⟩ := supp_props_of_isSimplexVec hy
  let S := Finset.univ.filter (0 < y ·)
  have hconst : ∀ w ∈ S, (M *ᵥ y) w = (M *ᵥ y) v := fun w hw ↦
    pre_weighted_ms_eq hW hy hmax (Finset.mem_filter.mp hw).2 hv
  have hdot : y ⬝ᵥ (M *ᵥ y) = ∑ w ∈ S, y w * (M *ᵥ y) w := by
    simp only [dotProduct]
    exact (Finset.sum_subset (Finset.subset_univ S) fun w _ hw ↦ by simp [hzero w hw]).symm
  have hsum_c : ∑ w ∈ S, y w * (M *ᵥ y) w = (∑ w ∈ S, y w) * (M *ᵥ y) v := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw ↦ by rw [hconst w hw]
  change ∑ w ∈ S, y w = 1 at hsumS; change y ⬝ᵥ (M *ᵥ y) = 1 at heq
  rw [hdot, hsum_c, hsumS, one_mul] at heq; exact heq

private lemma simplex_quad_le_one_of_clique_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hcliq_bd : ∀ K : Finset V, G.IsClique (K : Set V) → 2 ≤ #K →
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → W u v ≤ (#K : ℝ) / ((#K : ℝ) - 1))
    {x : V → ℝ} (hx : IsSimplexVec x) :
    x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ 1 := by
  classical
  have := nonempty_of_isSimplexVec hx
  obtain ⟨z, hz_simp, hz_max, hz_min⟩ := exists_min_supp_max_simplex_quad G W
  refine (hz_max x hx).trans ?_
  let K := Finset.univ.filter (0 < z ·)
  obtain ⟨hzero, hsumK, hKne⟩ := supp_props_of_isSimplexVec hz_simp
  change ∑ v ∈ K, z v = 1 at hsumK; change K.Nonempty at hKne
  have hcliq_set : G.IsClique {v : V | 0 < z v} :=
    pre_weighted_ms_isClique hW hz_simp hz_max hz_min
  have hcliq : G.IsClique (K : Set V) := fun u hu v hv huv ↦
    hcliq_set (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
  rcases Nat.lt_or_ge #K 2 with hK1 | hK2
  · have hK_pos : 0 < #K := Finset.card_pos.mpr hKne
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (show #K = 1 by omega)
    have hdot0 : z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) = 0 := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Finset.sum_subset (Finset.subset_univ K) fun u _ hu ↦ by simp [hzero u hu], hu₀,
        Finset.sum_singleton, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ K) fun v _ hv ↦ by simp [hzero v hv], hu₀,
        Finset.sum_singleton]; simp
    linarith
  · have hK2r : (2 : ℝ) ≤ #K := by exact_mod_cast hK2
    let c : ℝ := (#K : ℝ) / ((#K : ℝ) - 1)
    have hdot : z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) =
        ∑ u ∈ K, ∑ v ∈ K, (W ⊙ G.adjMatrix ℝ) u v * z u * z v := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Finset.sum_subset (Finset.subset_univ K) fun u _ hu ↦ by simp [hzero u hu]]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ K) fun v _ hv ↦ by
        simp [hzero v hv]]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle_c : z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) ≤ c * (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z)) := by
      have hdotA : c * (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z)) =
          ∑ u ∈ K, ∑ v ∈ K, c * G.adjMatrix ℝ u v * z u * z v := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ K) fun u _ hu ↦ by simp [hzero u hu]]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ K) fun v _ hv ↦ by simp [hzero v hv]]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot, hdotA]
      refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
      by_cases huv : u = v; · subst huv; simp
      have hA_nn : 0 ≤ G.adjMatrix ℝ u v := by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      have hW_le := hcliq_bd K hcliq hK2 u hu v hv huv
      have hzuv : 0 ≤ G.adjMatrix ℝ u v * z u * z v :=
        mul_nonneg (mul_nonneg hA_nn (hz_simp.1 u)) (hz_simp.1 v)
      calc (W ⊙ G.adjMatrix ℝ) u v * z u * z v = W u v * (G.adjMatrix ℝ u v * z u * z v) := by
              simp only [Matrix.hadamard_apply]; ring
        _ ≤ c * (G.adjMatrix ℝ u v * z u * z v) := mul_le_mul_of_nonneg_right hW_le hzuv
        _ = c * G.adjMatrix ℝ u v * z u * z v := by ring
    have hquadA := quad_adjMatrix_eq_one_sub_sum_sq_of_isClique hzero hsumK hcliq
    have hcs := sq_sum_le_card_mul_sum_sq_real K z; rw [hsumK, one_pow] at hcs
    have hK_pos : (0 : ℝ) < #K := by linarith
    have hinv : 1 / (#K : ℝ) ≤ ∑ v ∈ K, z v ^ 2 := (div_le_iff₀ hK_pos).mpr (by linarith)
    have hc_pos : 0 ≤ c := div_nonneg hK_pos.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left
      (show z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 1 - 1 / (#K : ℝ) by linarith) hc_pos
    have hprod : c * (1 - 1 / (#K : ℝ)) = 1 := by
      dsimp only [c]; field_simp [hK_pos.ne', show (#K : ℝ) - 1 ≠ 0 by linarith]
    linarith

private lemma simplex_eq_one_clique_case {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Matrix V V ℝ} {y : V → ℝ} [DecidablePred (0 < y ·)]
    (hy : IsSimplexVec y) (heq : y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) = 1)
    (hcliq : G.IsClique ((Finset.univ.filter (0 < y ·) : Finset V) : Set V))
    (hW_bd : ∀ u ∈ Finset.univ.filter (0 < y ·), ∀ v ∈ Finset.univ.filter (0 < y ·),
      u ≠ v → W u v ≤ (#(Finset.univ.filter (0 < y ·)) : ℝ) /
        ((#(Finset.univ.filter (0 < y ·)) : ℝ) - 1)) :
    let S := Finset.univ.filter (0 < y ·)
    2 ≤ #S ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → W u v = (#S : ℝ) / ((#S : ℝ) - 1)) ∧
      ∃ P : Fin #S → Finset V, IsCompleteMultipartiteOn G {v | 0 < y v} P ∧
        ∀ i, ∑ v ∈ P i, y v = 1 / (#S : ℝ) := by
  classical
  intro S
  obtain ⟨hzero, hsumS, hSne⟩ := supp_props_of_isSimplexVec hy
  change ∑ v ∈ S, y v = 1 at hsumS; change S.Nonempty at hSne
  have hS2 : 2 ≤ #S := by
    by_contra! hlt
    have hSpos0 : 0 < #S := Finset.card_pos.mpr hSne
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (show #S = 1 by omega)
    have hdot0 : y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) = 0 := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [hzero u hu], hu₀,
        Finset.sum_singleton, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by simp [hzero v hv], hu₀,
        Finset.sum_singleton]; simp
    linarith
  have hS2r : (2 : ℝ) ≤ #S := by exact_mod_cast hS2
  have hSpos : (0 : ℝ) < #S := by linarith
  let c : ℝ := (#S : ℝ) / ((#S : ℝ) - 1)
  have hdot : y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) =
      ∑ u ∈ S, ∑ v ∈ S, (W ⊙ G.adjMatrix ℝ) u v * y u * y v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [hzero u hu]]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by
      simp [hzero v hv]]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdotA : c * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) =
      ∑ u ∈ S, ∑ v ∈ S, c * G.adjMatrix ℝ u v * y u * y v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [hzero u hu]]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by simp [hzero v hv]]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ (c - W u v) * G.adjMatrix ℝ u v * y u * y v :=
    fun u hu v hv ↦ by
      by_cases huv : u = v; · subst huv; simp
      have hA_nn : 0 ≤ G.adjMatrix ℝ u v := by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hW_bd u hu v hv huv)) hA_nn)
        (hy.1 u)) (hy.1 v)
  have hdiff_sum : c * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) - y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) =
      ∑ u ∈ S, ∑ v ∈ S, (c - W u v) * G.adjMatrix ℝ u v * y u * y v := by
    rw [hdotA, hdot, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [Matrix.hadamard_apply]; ring
  have hle_c : y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) ≤ c * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
    linarith [Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ hterm_nn u hu v hv]
  have hquadA := quad_adjMatrix_eq_one_sub_sum_sq_of_isClique hzero hsumS hcliq
  have hcs := sq_sum_le_card_mul_sum_sq_real S y; rw [hsumS, one_pow] at hcs
  have hinv : 1 / (#S : ℝ) ≤ ∑ v ∈ S, y v ^ 2 := (div_le_iff₀ hSpos).mpr (by linarith)
  have hc_pos : 0 < c := div_pos hSpos (by linarith)
  have hprod : c * (1 - 1 / (#S : ℝ)) = 1 := by
    dsimp only [c]; field_simp [hSpos.ne', show (#S : ℝ) - 1 ≠ 0 by linarith]
  have hquad_eq : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 1 - 1 / (#S : ℝ) := by
    have hle1 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 1 - 1 / (#S : ℝ) := by linarith
    nlinarith
  have hc_eq : c * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) = y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) := by
    rw [hquad_eq, hprod, heq]
  have hdiff0 : ∑ u ∈ S, ∑ v ∈ S, (c - W u v) * G.adjMatrix ℝ u v * y u * y v = 0 := by linarith
  have hW_eq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → W u v = c := fun u hu v hv huv ↦ by
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
      Finset.sum_nonneg fun b hb ↦ hterm_nn a ha b hb).mp hdiff0 u hu
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦ hterm_nn u hu b hb).mp hu0 v hv
    have hadj : G.adjMatrix ℝ u v = 1 := by simp [SimpleGraph.adjMatrix_apply, hcliq hu hv huv]
    have hyu : 0 < y u := (Finset.mem_filter.mp hu).2
    have hyv : 0 < y v := (Finset.mem_filter.mp hv).2
    rw [hadj, mul_one] at hv0
    have hsub0 : c - W u v = 0 := by
      rcases mul_eq_zero.mp hv0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1' | h2' <;> linarith
      · linarith
    linarith
  have hcs_eq : (∑ v ∈ S, y v) ^ 2 = (#S : ℝ) * ∑ v ∈ S, y v ^ 2 := by
    rw [hsumS, show ∑ v ∈ S, y v ^ 2 = 1 / (#S : ℝ) by linarith, mul_one_div_cancel hSpos.ne']
    norm_num
  have hconst := (sq_sum_eq_card_mul_sum_sq_iff S y).mp hcs_eq
  have hy_val : ∀ u ∈ S, y u = 1 / (#S : ℝ) := fun u hu ↦ by
    have hs : ∑ v ∈ S, y v = (#S : ℝ) * y u := by
      rw [Finset.sum_congr rfl fun v hv ↦ hconst v hv u hu, Finset.sum_const, nsmul_eq_mul]
    rw [hsumS] at hs; exact (eq_div_iff hSpos.ne').mpr (by linarith)
  let eS : Fin #S ≃ {v : V // v ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨hS2, hW_eq, fun i ↦ {(eS i).1}, ?_, fun i ↦ by
    rw [Finset.sum_singleton]; exact hy_val _ (eS i).2⟩
  refine (isCompleteMultipartiteOn_iff G {v | 0 < y v} (fun i ↦ {(eS i).1})).mpr
    ⟨fun _ ↦ Finset.singleton_nonempty _, fun i j hij ↦ ?_, Set.ext fun v ↦ ?_,
      fun _ ↦ by simp [SimpleGraph.IsIndepSet, Set.pairwise_singleton],
      fun i j hij a ha b hb ↦ ?_⟩
  · simp only [Finset.disjoint_singleton]; exact fun hv ↦ hij (eS.injective (Subtype.ext hv))
  · simp only [Set.mem_iUnion, Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (Finset.mem_filter.mp (eS i).2).2,
      fun hv ↦ ⟨eS.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩, by simp⟩⟩
  · rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb; subst ha hb
    exact hcliq (eS i).2 (eS j).2 fun hv ↦ hij (eS.injective (Subtype.ext hv))

private lemma exists_clique_of_adj_parts {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {P' : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (P' i) (P' j))
    (hcomp : Pairwise fun i j ↦ G.IsCompleteBetween (P' i : Set V) (P' j : Set V))
    {u : V} {M : Finset (Fin r)} (hall : ∀ i ∈ M, ∃ z ∈ P' i, G.Adj u z) {i₀ : Fin r}
    (hi₀ : i₀ ∈ M) {z₀ : V} (hz₀_mem : z₀ ∈ P' i₀) (hz₀_adj : G.Adj u z₀) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧ #K = #M + 1 ∧ u ∈ K ∧ z₀ ∈ K ∧
      ∀ i ∈ M, ∃ z ∈ P' i, z ∈ K := by
  classical
  let f : Option M → V
    | none => u
    | some ⟨i, hi⟩ => if i = i₀ then z₀ else (hall i hi).choose
  have hf_mem : ∀ i : M, f (some i) ∈ P' i.1 := fun ⟨i, hi⟩ ↦ by
    by_cases hik : i = i₀; · subst hik; simp [f, hz₀_mem]
    simp [f, hik, (hall i hi).choose_spec.1]
  have hf_adj : ∀ i : M, G.Adj u (f (some i)) := fun ⟨i, hi⟩ ↦ by
    by_cases hik : i = i₀; · subst hik; simp [f, hz₀_adj]
    simp [f, hik, (hall i hi).choose_spec.2]
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) heq
    · rfl
    · exact False.elim ((hf_adj ⟨j, hj⟩).ne heq)
    · exact False.elim ((hf_adj ⟨i, hi⟩).ne heq.symm)
    · by_contra hij
      have hij' : i ≠ j := fun h ↦ hij (congrArg some (Subtype.ext h))
      exact Finset.disjoint_left.mp (hdisj hij') (hf_mem ⟨i, hi⟩) (heq ▸ hf_mem ⟨j, hj⟩)
  let K : Finset V := Finset.univ.image f
  have hK_cliq : G.IsClique (K : Set V) := by
    intro a ha b hb hab
    simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    rcases ha with ⟨_ | ⟨i, hi⟩, rfl⟩ <;> rcases hb with ⟨_ | ⟨j, hj⟩, rfl⟩
    · exact absurd rfl hab
    · exact hf_adj ⟨j, hj⟩
    · exact (hf_adj ⟨i, hi⟩).symm
    · have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
      exact hcomp hij (hf_mem ⟨i, hi⟩) (hf_mem ⟨j, hj⟩)
  have hK_card : #K = #M + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_coe]
  exact ⟨K, hK_cliq, hK_card, Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩,
    Finset.mem_image.mpr ⟨some ⟨i₀, hi₀⟩, Finset.mem_univ _, by simp [f]⟩,
    fun i hi ↦ ⟨f (some ⟨i, hi⟩), hf_mem ⟨i, hi⟩,
      Finset.mem_image.mpr ⟨some ⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩⟩

private lemma sum_weighted_adj_eq_M_parts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Matrix V V ℝ) {r : ℕ} {P' : Fin r → Finset V}
    {y' : V → ℝ} (hy'_nn : ∀ v, 0 ≤ y' v) (hdisj : Pairwise fun i j ↦ Disjoint (P' i) (P' j))
    (hsupp : (⋃ i, (P' i : Set V)) = {v : V | 0 < y' v}) (u : V) :
    let M : Finset (Fin r) := Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z
    ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u =
      ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then W u z * y' z else 0) := by
  classical
  intro M
  let U' : Finset V := Finset.univ.biUnion P'
  have hU'_coe : (U' : Set V) = {v : V | 0 < y' v} := by
    simpa [U', Finset.coe_biUnion] using hsupp
  have hzero' : ∀ v, v ∉ U' → y' v = 0 := fun v hv ↦
    le_antisymm (le_of_not_gt fun hm ↦ hv (Finset.mem_coe.mp (hU'_coe.symm ▸ hm))) (hy'_nn v)
  have hparts : ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u =
      ∑ i : Fin r, ∑ z ∈ P' i, (if G.Adj u z then W u z * y' z else 0) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ U') fun z _ hz ↦ by simp [hzero' z hz],
      Finset.sum_biUnion fun _ _ _ _ hij ↦ hdisj hij]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [hparts, ← Finset.sum_subset (Finset.subset_univ M)]
  intro i _ hi
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hno : ¬ G.Adj u z := fun hadj ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, z, hz, hadj⟩)
  simp [hno]

private lemma sum_M_adj_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    {P' : Fin r → Finset V} {y' : V → ℝ} (hy'_nn : ∀ v, 0 ≤ y' v)
    (hpart' : ∀ i, ∑ v ∈ P' i, y' v = 1 / (r : ℝ)) (u : V) (M : Finset (Fin r)) :
    ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) ≤ (#M : ℝ) / (r : ℝ) := by
  calc ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0)
      ≤ ∑ _i ∈ M, (1 / (r : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
        rw [← hpart' i]; refine Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs <;> [exact le_rfl; exact hy'_nn z]
    _ = (#M : ℝ) / (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma adj_parts_nonempty_of_sum_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Matrix V V ℝ} {r : ℕ} {P' : Fin r → Finset V} {y' : V → ℝ}
    (hy'_nn : ∀ v, 0 ≤ y' v) (hdisj : Pairwise fun i j ↦ Disjoint (P' i) (P' j))
    (hsupp : (⋃ i, (P' i : Set V)) = {v : V | 0 < y' v}) {u : V}
    (hAu' : ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u = 1) :
    1 ≤ #(Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z) := by
  classical
  by_contra! hm0
  have hM_empty : (Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have h0 : ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u = 0 := by
    rw [sum_weighted_adj_eq_M_parts G W hy'_nn hdisj hsupp u, hM_empty, Finset.sum_empty]
  linarith

private lemma adj_parts_rigidity_of_sum_bound {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {P' : Fin r → Finset V} {y' : V → ℝ}
    (hy'_nn : ∀ v, 0 ≤ y' v) (hy'_pos : ∀ i, ∀ z ∈ P' i, 0 < y' z)
    (hpart' : ∀ i, ∑ v ∈ P' i, y' v = 1 / (r : ℝ))
    {u w : V} {k₀ : Fin r} (hwk₀ : w ∈ P' k₀) (hnadj : ¬ G.Adj u w)
    (hm_pos : 1 ≤ #(Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z))
    (hm_eq : #(Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z) = r - 1)
    {c_up : ℝ} (hc_pos : 0 < c_up)
    (hlower : 1 ≤ c_up * ∑ i ∈ Finset.univ.filter (fun i ↦ ∃ z ∈ P' i, G.Adj u z),
      ∑ z ∈ P' i, (if G.Adj u z then y' z else 0))
    (hupper : ∑ i ∈ Finset.univ.filter (fun i ↦ ∃ z ∈ P' i, G.Adj u z),
      ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) ≤
        (#(Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z) : ℝ) / (r : ℝ))
    (hc_eq1 : c_up * ((#(Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z) : ℝ) / (r : ℝ)) = 1) :
    let M := Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z
    k₀ ∉ M ∧ M = Finset.univ.erase k₀ ∧ (∀ z ∈ P' k₀, ¬ G.Adj u z) ∧
      (∀ j : Fin r, j ≠ k₀ → ∀ z ∈ P' j, G.Adj u z) ∧
      (∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) = (#M : ℝ) / (r : ℝ)) := by
  classical
  intro M
  have hpart_adj_sum : ∀ i : Fin r,
      ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) ≤ 1 / (r : ℝ) := fun i ↦ by
    rw [← hpart' i]
    refine Finset.sum_le_sum fun z _ ↦ ?_; split_ifs <;> [exact le_rfl; exact hy'_nn z]
  have hk₀_not_M : k₀ ∉ M := by
    intro hk₀M
    have hk₀_lt : ∑ z ∈ P' k₀, (if G.Adj u z then y' z else 0) ≤ 1 / (r : ℝ) - y' w := by
      have hsub_le : ∑ z ∈ P' k₀, (if G.Adj u z then y' z else 0) + y' w ≤ ∑ z ∈ P' k₀, y' z := by
        rw [← Finset.add_sum_erase _ _ hwk₀, ← Finset.add_sum_erase _ _ hwk₀]
        have hite_w : (if G.Adj u w then y' w else 0) = 0 := by simp [hnadj]
        rw [hite_w, zero_add, add_comm]
        exact add_le_add_right (Finset.sum_le_sum fun z _ ↦ by
          split_ifs <;> [exact le_rfl; exact hy'_nn z]) _
      linarith [hpart' k₀]
    have hsumM_strict :
        ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) ≤ (#M : ℝ) / (r : ℝ) - y' w := by
      rw [← Finset.add_sum_erase _ _ hk₀M]
      have herase_le :
          ∑ i ∈ M.erase k₀, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) ≤
            ((#M : ℝ) - 1) / (r : ℝ) := by
        calc ∑ i ∈ M.erase k₀, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0)
            ≤ ∑ _i ∈ M.erase k₀, (1 / (r : ℝ)) := Finset.sum_le_sum fun i _ ↦ hpart_adj_sum i
          _ = ((#M : ℝ) - 1) / (r : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hk₀M, nsmul_eq_mul,
                Nat.cast_sub hm_pos, Nat.cast_one]; ring
      linarith [show (1 / (r : ℝ) - y' w) + ((#M : ℝ) - 1) / (r : ℝ) =
        (#M : ℝ) / (r : ℝ) - y' w by ring]
    have hy'w_pos : 0 < y' w := hy'_pos k₀ w hwk₀
    have hmul_strict := mul_le_mul_of_nonneg_left hsumM_strict hc_pos.le
    have hlt_one : c_up * ((#M : ℝ) / (r : ℝ) - y' w) < c_up * ((#M : ℝ) / (r : ℝ)) := by
      nlinarith
    linarith
  have hM_erase : M = Finset.univ.erase k₀ :=
    Finset.eq_of_subset_of_card_le (fun i hi ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hk₀_not_M (h ▸ hi), Finset.mem_univ i⟩)
      (by
        change #M = r - 1 at hm_eq
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
          Fintype.card_fin]; omega)
  have hno_k₀ : ∀ z ∈ P' k₀, ¬ G.Adj u z := fun z hz hadj ↦
    hk₀_not_M (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, z, hz, hadj⟩)
  have hsumM_eq : ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) = (#M : ℝ) / (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hupper hc_pos.le
    exact mul_left_cancel₀ hc_pos.ne' (by linarith)
  have hsum_j_eq : ∀ j ∈ M, ∑ z ∈ P' j, (if G.Adj u z then y' z else 0) = 1 / (r : ℝ) := by
    intro j hj; by_contra hne_j
    have hlt_j : ∑ z ∈ P' j, (if G.Adj u z then y' z else 0) < 1 / (r : ℝ) :=
      lt_of_le_of_ne (hpart_adj_sum j) hne_j
    have herase_le :
        ∑ i ∈ M.erase j, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) ≤
          ((#M : ℝ) - 1) / (r : ℝ) := by
      calc ∑ i ∈ M.erase j, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0)
          ≤ ∑ _i ∈ M.erase j, (1 / (r : ℝ)) := Finset.sum_le_sum fun i _ ↦ hpart_adj_sum i
        _ = ((#M : ℝ) - 1) / (r : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul,
              Nat.cast_sub hm_pos, Nat.cast_one]; ring
    rw [← Finset.add_sum_erase _ _ hj] at hsumM_eq
    linarith [show 1 / (r : ℝ) + ((#M : ℝ) - 1) / (r : ℝ) = (#M : ℝ) / (r : ℝ) by ring]
  have hall_other : ∀ j : Fin r, j ≠ k₀ → ∀ z ∈ P' j, G.Adj u z := by
    intro j hj z hz
    have hjM : j ∈ M := hM_erase.symm ▸ Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hsum_diff : ∑ v ∈ P' j, (y' v - if G.Adj u v then y' v else 0) = 0 := by
      rw [Finset.sum_sub_distrib, hpart' j, hsum_j_eq j hjM, sub_self]
    have hterm_nn : ∀ v ∈ P' j, 0 ≤ y' v - if G.Adj u v then y' v else 0 := fun v _ ↦ by
      split_ifs <;> linarith [hy'_nn v]
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_diff z hz
    by_contra hn; simp [hn] at hz0; linarith [hy'_pos j z hz]
  exact ⟨hk₀_not_M, hM_erase, hno_k₀, hall_other, hsumM_eq⟩

private lemma insert_part_isCompleteMultipartiteOn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r : ℕ} {y y' : V → ℝ} {u w : V} {k₀ : Fin r} {P' : Fin r → Finset V}
    (hP' : IsCompleteMultipartiteOn G {v | 0 < y' v} P')
    (hpart' : ∀ i, ∑ v ∈ P' i, y' v = 1 / (r : ℝ)) (hyu : 0 < y u)
    (hy'_apply : ∀ v, y' v = if v = w then y w + y u else if v = u then 0 else y v)
    (hpos_iff : ∀ v, 0 < y' v ↔ v ≠ u ∧ 0 < y v)
    (hwk₀ : w ∈ P' k₀) (hu_not : ∀ i, u ∉ P' i)
    (hno_k₀ : ∀ z ∈ P' k₀, ¬ G.Adj u z)
    (hall_other : ∀ j : Fin r, j ≠ k₀ → ∀ z ∈ P' j, G.Adj u z) :
    let P : Fin r → Finset V := fun i ↦ if i = k₀ then insert u (P' k₀) else P' i
    IsCompleteMultipartiteOn G {v | 0 < y v} P ∧ ∀ i, ∑ v ∈ P i, y v = 1 / (r : ℝ) := by
  intro P
  rcases (isCompleteMultipartiteOn_iff G {v | 0 < y' v} P').mp hP' with
    ⟨hP'_ne, hP'_disj, hP'_supp, hP'_indep, hP'_comp⟩
  refine ⟨(isCompleteMultipartiteOn_iff G {v | 0 < y v} P).mpr
    ⟨fun i ↦ by dsimp only [P]; split_ifs; exacts [Finset.insert_nonempty _ _, hP'_ne i],
      fun i j hij ↦ ?_, Set.ext fun v ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> simp only [P, hi, hj, ↓reduceIte]
    exacts [absurd (hi.trans hj.symm) hij,
      Finset.disjoint_insert_left.mpr ⟨hu_not j, hP'_disj (hi ▸ hij)⟩,
      Finset.disjoint_insert_right.mpr ⟨hu_not i, hP'_disj (hj ▸ hij)⟩, hP'_disj hij]
  · have hunP : v ∈ (⋃ i, (P i : Set V)) ↔ v = u ∨ v ∈ (⋃ i, (P' i : Set V)) := by
      simp only [P, Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun hv ↦ ⟨k₀, by simp [hv]⟩) fun ⟨i, hi⟩ ↦ ?_⟩
      · by_cases hik : i = k₀
        · rw [hik] at hi; simp only [↓reduceIte] at hi
          exact (Finset.mem_insert.mp hi).imp_right fun h ↦ ⟨k₀, h⟩
        · simp only [hik, ↓reduceIte] at hi; exact Or.inr ⟨i, hi⟩
      · by_cases hik : i = k₀
        · rw [hik] at hi
          exact ⟨k₀, by
            simp only [↓reduceIte, Finset.mem_coe, Finset.mem_insert]; exact Or.inr hi⟩
        · exact ⟨i, by simp [hik, hi]⟩
    rw [hunP, hP'_supp]; change v = u ∨ 0 < y' v ↔ 0 < y v; rw [hpos_iff v]
    by_cases hvu : v = u <;> simp [hvu, hyu]
  · by_cases hik : i = k₀ <;> simp only [P, hik, ↓reduceIte]
    · intro a ha b hb hab; rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      exacts [absurd rfl hab, hno_k₀ b hb, (hno_k₀ a ha ·.symm), hP'_indep k₀ ha hb hab]
    · exact hP'_indep i
  · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> simp only [P, hi, hj, ↓reduceIte]
    · exact absurd (hi.trans hj.symm) hij
    · intro a ha b hb; rw [Finset.coe_insert, Set.mem_insert_iff] at ha
      exact ha.elim (fun h ↦ h ▸ hall_other j (Ne.symm (hi ▸ hij)) b hb)
        fun h ↦ hP'_comp (hi ▸ hij) h hb
    · intro a ha b hb; rw [Finset.coe_insert, Set.mem_insert_iff] at hb
      exact hb.elim (fun h ↦ h ▸ (hall_other i (hj ▸ hij) a ha).symm)
        fun h ↦ hP'_comp (hj ▸ hij) ha h
    · exact hP'_comp hij
  · by_cases hik : i = k₀ <;> simp only [P, hik, ↓reduceIte]
    · rw [Finset.sum_insert (hu_not k₀), ← Finset.add_sum_erase _ _ hwk₀]
      have hsk := hpart' k₀; rw [← Finset.add_sum_erase _ _ hwk₀] at hsk
      have hy'w : y' w = y w + y u := by simp [hy'_apply]
      have herase : ∑ z ∈ (P' k₀).erase w, y z = ∑ z ∈ (P' k₀).erase w, y' z :=
        Finset.sum_congr rfl fun z hz ↦ by
          rw [hy'_apply]
          simp [Finset.ne_of_mem_erase hz,
            show z ≠ u from fun h ↦ hu_not k₀ (h ▸ Finset.mem_of_mem_erase hz)]
      rw [herase]; linarith
    · rw [Finset.sum_congr rfl (g := y') fun z hz ↦ (by
        rw [hy'_apply]
        have hzw : z ≠ w := fun h ↦ Finset.disjoint_left.mp (hP'_disj hik) hz (h ▸ hwk₀)
        have hzu : z ≠ u := fun h ↦ hu_not i (h ▸ hz)
        simp [hzw, hzu] : y' z = y z).symm, hpart' i]

private lemma weighted_ms_eq_one_rigidity {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hle : ∀ z : V → ℝ, IsSimplexVec z → z ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ z) ≤ 1)
    (Q : ℕ → (V → ℝ) → Prop)
    (hClique : ∀ y : V → ℝ, IsSimplexVec y →
      G.IsClique {v : V | 0 < y v} → y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) = 1 →
      ∃ (r : ℕ) (P : Fin r → Finset V), 2 ≤ r ∧
        IsCompleteMultipartiteOn G {v | 0 < y v} P ∧ Q r y ∧ ∀ i, ∑ v ∈ P i, y v = 1 / (r : ℝ))
    (hExtend : ∀ (y y' : V → ℝ) (u w : V) (r : ℕ) (k₀ : Fin r) (P' : Fin r → Finset V),
      IsSimplexVec y → IsSimplexVec y' → 2 ≤ r → 0 < y u → 0 < y w → u ≠ w → ¬ G.Adj u w →
      (∀ v, 0 < y' v ↔ v ≠ u ∧ 0 < y v) →
      ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u = 1 →
      IsCompleteMultipartiteOn G {v | 0 < y' v} P' → Q r y' →
      (∀ i, ∑ v ∈ P' i, y' v = 1 / (r : ℝ)) → w ∈ P' k₀ →
      (∀ z ∈ P' k₀, ¬ G.Adj u z) ∧ (∀ j : Fin r, j ≠ k₀ → ∀ z ∈ P' j, G.Adj u z) ∧ Q r y)
    {x : V → ℝ} (hx : IsSimplexVec x) (heq : x ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ x) = 1) :
    ∃ (r : ℕ) (P : Fin r → Finset V), 2 ≤ r ∧
      IsCompleteMultipartiteOn G {v | 0 < x v} P ∧ Q r x ∧ ∀ i, ∑ v ∈ P i, x v = 1 / (r : ℝ) := by
  classical
  let supp : (V → ℝ) → Finset V := fun y ↦ Finset.univ.filter (0 < y ·)
  suffices ∀ (k : ℕ) (y : V → ℝ), IsSimplexVec y →
      y ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y) = 1 → #(supp y) = k →
      ∃ (r : ℕ) (P : Fin r → Finset V), 2 ≤ r ∧
        IsCompleteMultipartiteOn G {v | 0 < y v} P ∧ Q r y ∧
        ∀ i, ∑ v ∈ P i, y v = 1 / (r : ℝ) from this #(supp x) x hx heq rfl
  intro k
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  intro y hy hyeq hcard
  let S := supp y
  by_cases hcliq : G.IsClique (S : Set V)
  · exact hClique y hy (fun a ha b hb hab ↦
      hcliq (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩) hab) hyeq
  · simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hcliq
    obtain ⟨u, hu, w, hw, huw_ne, hnadj⟩ := hcliq
    have hyu : 0 < y u := (Finset.mem_filter.mp hu).2
    have hyw : 0 < y w := (Finset.mem_filter.mp hw).2
    have hAu := kkt_eq_one_of_simplex_eq_one hW hle hy hyeq hyu
    have hAw := kkt_eq_one_of_simplex_eq_one hW hle hy hyeq hyw
    obtain ⟨y', hy'_apply, hy'_simp, hpos_iff, hquad_eq, hAu'_eq⟩ :=
      simplex_mass_transfer_hadamard G hW hy huw_ne.symm (fun h ↦ hnadj h.symm) hyw hyu
    have hy'_eq : y' ⬝ᵥ ((W ⊙ G.adjMatrix ℝ) *ᵥ y') = 1 := by
      rw [hquad_eq, hAw, hAu, hyeq]; ring
    have hAu' : ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u = 1 := hAu'_eq.trans hAu
    have hsupp_y' : supp y' = S.erase u := by
      ext v; simp only [supp, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, hpos_iff v]
    have hlt_card : #(supp y') < k := by
      rw [hsupp_y', Finset.card_erase_of_mem hu, ← hcard]
      exact Nat.sub_lt (Finset.card_pos.mpr ⟨u, hu⟩) zero_lt_one
    obtain ⟨r, P', hr2, hP', hQ', hpart'⟩ :=
      ih #(supp y') hlt_card y' hy'_simp hy'_eq rfl
    rcases (isCompleteMultipartiteOn_iff G {v | 0 < y' v} P').mp hP' with
      ⟨_, _, hP'_supp, _, _⟩
    obtain ⟨k₀, hwk₀⟩ : ∃ k₀, w ∈ P' k₀ := by
      have hw_u : w ∈ ⋃ i, (P' i : Set V) := by
        rw [hP'_supp]; change 0 < y' w; exact (hpos_iff w).mpr ⟨huw_ne.symm, hyw⟩
      simpa using hw_u
    have hy'_pos : ∀ i, ∀ z ∈ P' i, 0 < y' z := fun i z hz ↦
      Set.ext_iff.mp hP'_supp z |>.mp (Set.mem_iUnion.mpr ⟨i, hz⟩)
    have hu_not : ∀ i, u ∉ P' i := fun i hui ↦ ((hpos_iff u).mp (hy'_pos i u hui)).1 rfl
    obtain ⟨hno_k₀, hall_other, hQ⟩ :=
      hExtend y y' u w r k₀ P' hy hy'_simp hr2 hyu hyw huw_ne hnadj hpos_iff hAu'
        hP' hQ' hpart' hwk₀
    obtain ⟨hP, hpart⟩ := insert_part_isCompleteMultipartiteOn hP' hpart' hyu
      hy'_apply hpos_iff hwk₀ hu_not hno_k₀ hall_other
    exact ⟨r, _, hr2, hP, hQ, hpart⟩

end SharedRigidity

/-! ### 4. Vertex-Clique Generalized Motzkin–Straus (`lem:generalized-MS-inequality`) -/

section GeneralizedMS

/-- **Generalized Motzkin–Straus inequality (`lem:generalized-MS-inequality`)**: for any finite
simple graph `G` (even allowing isolated vertices) and simplex vector `x ∈ Δ^{n-1}`,
`x ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ 1`. -/
theorem generalized_ms_ineq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsSimplexVec x) :
    x ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ 1 := by
  refine simplex_quad_le_one_of_clique_bound (isSymm_vertexCliqueWeightMatrix G) ?_ hx
  intro K hK hK2 u hu v hv _
  have h1 := ratio_le_of_le hK2 (hK.card_le_vertexCliqueNum hu)
  have h2 := ratio_le_of_le hK2 (hK.card_le_vertexCliqueNum hv)
  simp only [vertexCliqueWeightMatrix_apply]; linarith

/-- **Generalized Motzkin–Straus equality characterization (`lem:generalized-MS-inequality`)**:
for any finite simple graph `G` and `x ∈ Δ^{n-1}`,
`x ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) = 1` iff `{v : V | 0 < x v}` admits a
complete `r`-partite partition `P` (`2 ≤ r`) with `G.vertexCliqueNum v = r` for all `v ∈ supp(x)`
and `∑ v ∈ P i, x v = 1 / r` for every part `i`. -/
theorem generalized_ms_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsSimplexVec x) :
    x ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) = 1 ↔
      ∃ (r : ℕ) (P : Fin r → Finset V), 2 ≤ r ∧
        IsCompleteMultipartiteOn G {v | 0 < x v} P ∧
        (∀ v, 0 < x v → G.vertexCliqueNum v = r) ∧
        (∀ i, ∑ v ∈ P i, x v = 1 / (r : ℝ)) := by
  classical
  constructor
  · intro heq
    let W := vertexCliqueWeightMatrix G
    refine weighted_ms_eq_one_rigidity (isSymm_vertexCliqueWeightMatrix G)
      (fun _ hz ↦ generalized_ms_ineq hz)
      (fun r z ↦ ∀ v, 0 < z v → G.vertexCliqueNum v = r) ?_ ?_ hx heq
    · intro y hy hcliq_set hyeq
      let S := Finset.univ.filter (0 < y ·)
      have hcliq : G.IsClique (S : Set V) := fun u hu v hv huv ↦
        hcliq_set (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
      have hW_bd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → W u v ≤ (#S : ℝ) / ((#S : ℝ) - 1) := by
        intro u hu v hv huv
        have hS2 : 2 ≤ #S := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
        have h1 := ratio_le_of_le hS2 (hcliq.card_le_vertexCliqueNum hu)
        have h2 := ratio_le_of_le hS2 (hcliq.card_le_vertexCliqueNum hv)
        simp only [W, vertexCliqueWeightMatrix_apply]; linarith
      obtain ⟨hS2, hW_eq, P, hP, hpart⟩ := simplex_eq_one_clique_case hy hyeq hcliq hW_bd
      refine ⟨#S, P, hS2, hP, fun v hv ↦ ?_, hpart⟩
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      obtain ⟨w, hwS, hwv⟩ := Finset.exists_mem_ne hS2 v
      have hWeq := hW_eq v hvS w hwS hwv.symm
      have hv_ge : #S ≤ G.vertexCliqueNum v := hcliq.card_le_vertexCliqueNum hvS
      have h1 := ratio_le_of_le hS2 hv_ge
      have h2 := ratio_le_of_le hS2 (hcliq.card_le_vertexCliqueNum hwS)
      simp only [vertexCliqueWeightMatrix_apply] at hWeq
      exact eq_of_ratio_eq (hS2.trans hv_ge) hS2 (by linarith)
    · intro y y' u w r k₀ P' hy hy' hr2 hyu _ _ hnadj hpos_iff hAu' hP' hcl' hpart' hwk₀
      rcases (isCompleteMultipartiteOn_iff G {v | 0 < y' v} P').mp hP' with
        ⟨_, hP'_disj, hP'_supp, _, hP'_comp⟩
      have hy'_pos : ∀ i, ∀ z ∈ P' i, 0 < y' z := fun i z hz ↦
        Set.ext_iff.mp hP'_supp z |>.mp (Set.mem_iUnion.mpr ⟨i, hz⟩)
      let M : Finset (Fin r) := Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z
      let m : ℕ := #M
      have hallM : ∀ i ∈ M, ∃ z ∈ P' i, G.Adj u z := fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hm_lt : m < r := by
        by_contra! hm_ge
        have hM_univ : M = Finset.univ := Finset.eq_univ_of_card M (by
          have hle := Finset.card_le_univ M; simp only [Fintype.card_fin] at hle ⊢; omega)
        let i₀ : Fin r := ⟨0, by omega⟩
        obtain ⟨z₀, hz₀_mem, hz₀_adj⟩ := hallM i₀ (hM_univ.symm ▸ Finset.mem_univ i₀)
        obtain ⟨K, hK_cliq, hK_card, _, hz₀K, _⟩ := exists_clique_of_adj_parts hP'_disj hP'_comp
          hallM (hM_univ.symm ▸ Finset.mem_univ i₀) hz₀_mem hz₀_adj
        have hK_le := hK_cliq.card_le_vertexCliqueNum hz₀K
        have hz₀_cl := hcl' z₀ (hy'_pos i₀ z₀ hz₀_mem)
        have hM_card : #M = r := by rw [hM_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hm_pos : 1 ≤ m := adj_parts_nonempty_of_sum_one hy'.1 hP'_disj hP'_supp hAu'
      obtain ⟨i₀_M, hi₀_M⟩ := Finset.card_pos.mp hm_pos
      obtain ⟨z_M, hz_M_mem, hz_M_adj⟩ := hallM i₀_M hi₀_M
      obtain ⟨Km, hKm_cliq, hKm_card, huKm, _, _⟩ :=
        exists_clique_of_adj_parts hP'_disj hP'_comp hallM hi₀_M hz_M_mem hz_M_adj
      have hm1_le_u : m + 1 ≤ G.vertexCliqueNum u :=
        hKm_card ▸ hKm_cliq.card_le_vertexCliqueNum huKm
      have hm2 : 2 ≤ m + 1 := by omega
      have hru_le := ratio_le_of_le hm2 hm1_le_u
      have hr2_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hr_pos : (0 : ℝ) < r := by linarith
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      let cu : ℝ := (1 / 2 : ℝ) *
        ((G.vertexCliqueNum u : ℝ) / ((G.vertexCliqueNum u : ℝ) - 1) + (r : ℝ) / ((r : ℝ) - 1))
      let cm : ℝ := (1 / 2 : ℝ) *
        (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1) + (r : ℝ) / ((r : ℝ) - 1))
      have hcu_le_cm : cu ≤ cm := by dsimp only [cu, cm]; linarith
      have hcu_pos : 0 < cu := by
        have hu2 : (2 : ℝ) ≤ G.vertexCliqueNum u := by exact_mod_cast hm2.trans hm1_le_u
        have h1 : (0 : ℝ) ≤ (G.vertexCliqueNum u : ℝ) / ((G.vertexCliqueNum u : ℝ) - 1) :=
          div_nonneg (by linarith) (by linarith)
        have h2 : (0 : ℝ) < (r : ℝ) / ((r : ℝ) - 1) := div_pos hr_pos hr1_pos
        dsimp only [cu]; linarith
      have hAu'_split : ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u =
          cu * ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) := by
        rw [sum_weighted_adj_eq_M_parts G W hy'.1 hP'_disj hP'_supp u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        split_ifs
        · simp only [W, vertexCliqueWeightMatrix_apply, hcl' z (hy'_pos i z hz), cu]
        · ring
      have hsumM_le := sum_M_adj_le G hy'.1 hpart' u M
      have hcm_bound : cm * ((m : ℝ) / (r : ℝ)) =
          1 - (((r : ℝ) - 1 - (m : ℝ)) * (2 * (r : ℝ) - 1)) / (2 * (r : ℝ) * ((r : ℝ) - 1)) := by
        dsimp only [cm]; push_cast
        field_simp [show (m : ℝ) ≠ 0 by linarith, hr_pos.ne', hr1_pos.ne']; ring
      have hm_le_r1 : (m : ℝ) ≤ (r : ℝ) - 1 := by
        have hnat : m ≤ r - 1 := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ r)]; exact_mod_cast hnat
      have hdiff_nn : 0 ≤ (((r : ℝ) - 1 - (m : ℝ)) * (2 * (r : ℝ) - 1)) /
          (2 * (r : ℝ) * ((r : ℝ) - 1)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) hr1_pos.le)
      have hm_div_nn : 0 ≤ (m : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg m) hr_pos.le
      have hchain1 : 1 ≤ cu * ((m : ℝ) / (r : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hsumM_le hcu_pos.le; linarith [hAu', hAu'_split]
      have hchain2 : cu * ((m : ℝ) / (r : ℝ)) ≤ cm * ((m : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hcu_le_cm hm_div_nn
      have hm_eq_r1 : m = r - 1 := by
        have h0 : (((r : ℝ) - 1 - (m : ℝ)) * (2 * (r : ℝ) - 1)) /
            (2 * (r : ℝ) * ((r : ℝ) - 1)) = 0 := by linarith
        have hmul0 := (div_eq_zero_iff.mp h0).resolve_right (by positivity)
        have hm_real_eq : (m : ℝ) = (r : ℝ) - 1 := by
          rcases mul_eq_zero.mp hmul0 with h1 | h2 <;> linarith
        have hcast : (m : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, hm_real_eq]
        exact Nat.cast_injective hcast
      have hcm_eq1 : cm * ((m : ℝ) / (r : ℝ)) = 1 := by
        rw [hcm_bound, hm_eq_r1, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
      have hcu_eq1 : cu * ((m : ℝ) / (r : ℝ)) = 1 := by linarith
      have hcu_eq_cm : cu = cm := by
        have hm_div_pos : 0 < (m : ℝ) / (r : ℝ) := div_pos (by linarith) hr_pos; nlinarith
      have hu_cl_eq : G.vertexCliqueNum u = r := by
        have h1 : (G.vertexCliqueNum u : ℝ) / ((G.vertexCliqueNum u : ℝ) - 1) =
            (r : ℝ) / ((r : ℝ) - 1) := by
          have : ((m + 1 : ℕ) : ℝ) = r := by rw [hm_eq_r1, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          dsimp only [cu, cm] at hcu_eq_cm; rw [this] at hcu_eq_cm; linarith
        exact eq_of_ratio_eq (hm2.trans hm1_le_u) hr2 h1
      obtain ⟨_, _, hno_k₀, hall_other, _⟩ := adj_parts_rigidity_of_sum_bound hy'.1 hy'_pos hpart'
        hwk₀ hnadj hm_pos hm_eq_r1 hcu_pos (by linarith [hAu', hAu'_split]) hsumM_le hcu_eq1
      refine ⟨hno_k₀, hall_other, fun v hv ↦ ?_⟩
      by_cases hvu : v = u
      · exact hvu ▸ hu_cl_eq
      · exact hcl' v ((hpos_iff v).mpr ⟨hvu, hv⟩)
  · rintro ⟨r, P, hr2, hP, hcl, hpart⟩
    refine quad_eq_one_of_constant_weight_partition hr2 hx hP hpart fun u v hu hv _ ↦ ?_
    simp only [vertexCliqueWeightMatrix_apply, hcl u hu, hcl v hv]; ring

end GeneralizedMS

/-! ### 5. Edge-Clique Weighted Motzkin–Straus (`coro:weighted-MS-inequality`) -/

section EdgeWeightedMS

/-- **Weighted Motzkin–Straus inequality (`coro:weighted-MS-inequality`)**: for any finite
simple graph `G` and simplex vector `x ∈ Δ^{n-1}`,
`x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ 1`. -/
theorem weighted_ms_ineq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsSimplexVec x) :
    x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) ≤ 1 := by
  refine simplex_quad_le_one_of_clique_bound (isSymm_edgeCliqueWeightMatrix G) ?_ hx
  intro K hK hK2 u hu v hv _
  have hK_le : #K ≤ G.edgeCliqueNum s(u, v) := hK.card_le_edgeCliqueNum fun z hz ↦ by
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  simpa only [edgeCliqueWeightMatrix_apply] using ratio_le_of_le hK2 hK_le

/-- Edge-sum expansion of `x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x)`. -/
theorem weighted_ms_sum_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) * x u * x v,
          fun u v ↦ by simp only [Sym2.eq_swap]; ring⟩ e := by
  rw [dotProduct_hadamard_adjMatrix_mulVec G (edgeCliqueWeightMatrix G)
    (isSymm_edgeCliqueWeightMatrix G) x]
  rfl

/-- **Weighted Motzkin–Straus inequality in edge-sum form (`coro:weighted-MS-inequality`)**:
for any finite simple graph `G` and simplex vector `x ∈ Δ^{n-1}`,
`2 * ∑_{uv ∈ E(G)} (cl(uv) / (cl(uv) - 1)) x_u x_v ≤ 1`. -/
theorem weighted_ms_sum_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsSimplexVec x) :
    2 * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦
        ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) * x u * x v,
        fun u v ↦ by simp only [Sym2.eq_swap]; ring⟩ e ≤ 1 := by
  rw [← weighted_ms_sum_eq G x]; exact weighted_ms_ineq hx

/-- **Weighted Motzkin–Straus equality characterization (`coro:weighted-MS-inequality`)**:
for any finite simple graph `G` and `x ∈ Δ^{n-1}`,
`x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) = 1` iff `{v : V | 0 < x v}` admits a
complete `r`-partite partition `P` (`2 ≤ r`) with `G.edgeCliqueNum s(u, v) = r` for all adjacent
`u, v ∈ supp(x)` and `∑ v ∈ P i, x v = 1 / r` for every part `i`. -/
theorem weighted_ms_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsSimplexVec x) :
    x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) = 1 ↔
      ∃ (r : ℕ) (P : Fin r → Finset V), 2 ≤ r ∧
        IsCompleteMultipartiteOn G {v | 0 < x v} P ∧
        (∀ u v, 0 < x u → 0 < x v → G.Adj u v → G.edgeCliqueNum s(u, v) = r) ∧
        (∀ i, ∑ v ∈ P i, x v = 1 / (r : ℝ)) := by
  classical
  constructor
  · intro heq
    let W := edgeCliqueWeightMatrix G
    refine weighted_ms_eq_one_rigidity (isSymm_edgeCliqueWeightMatrix G)
      (fun _ hz ↦ weighted_ms_ineq hz)
      (fun r z ↦ ∀ u v, 0 < z u → 0 < z v → G.Adj u v → G.edgeCliqueNum s(u, v) = r) ?_ ?_ hx heq
    · intro y hy hcliq_set hyeq
      let S := Finset.univ.filter (0 < y ·)
      have hcliq : G.IsClique (S : Set V) := fun u hu v hv huv ↦
        hcliq_set (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
      have hW_bd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → W u v ≤ (#S : ℝ) / ((#S : ℝ) - 1) := by
        intro u hu v hv huv
        have hS2 : 2 ≤ #S := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
        have hKu : #S ≤ G.edgeCliqueNum s(u, v) := hcliq.card_le_edgeCliqueNum fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        simpa only [W, edgeCliqueWeightMatrix_apply] using ratio_le_of_le hS2 hKu
      obtain ⟨hS2, hW_eq, P, hP, hpart⟩ := simplex_eq_one_clique_case hy hyeq hcliq hW_bd
      refine ⟨#S, P, hS2, hP, fun u v hu hv hadj ↦ ?_, hpart⟩
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hWeq := hW_eq u huS v hvS hadj.ne
      have hK_le : #S ≤ G.edgeCliqueNum s(u, v) := hcliq.card_le_edgeCliqueNum fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      simp only [edgeCliqueWeightMatrix_apply] at hWeq
      exact eq_of_ratio_eq (hS2.trans hK_le) hS2 hWeq
    · intro y y' u w r k₀ P' hy hy' hr2 _ _ _ hnadj hpos_iff hAu' hP' hcl' hpart' hwk₀
      rcases (isCompleteMultipartiteOn_iff G {v | 0 < y' v} P').mp hP' with
        ⟨_, hP'_disj, hP'_supp, _, hP'_comp⟩
      have hy'_pos : ∀ i, ∀ z ∈ P' i, 0 < y' z := fun i z hz ↦
        Set.ext_iff.mp hP'_supp z |>.mp (Set.mem_iUnion.mpr ⟨i, hz⟩)
      let M : Finset (Fin r) := Finset.univ.filter fun i ↦ ∃ z ∈ P' i, G.Adj u z
      let m : ℕ := #M
      have hallM : ∀ i ∈ M, ∃ z ∈ P' i, G.Adj u z := fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hm_lt : m < r := by
        by_contra! hm_ge
        have hM_univ : M = Finset.univ := Finset.eq_univ_of_card M (by
          have hle := Finset.card_le_univ M; simp only [Fintype.card_fin] at hle ⊢; omega)
        let i₀ : Fin r := ⟨0, by omega⟩; let i₁ : Fin r := ⟨1, by omega⟩
        have hi₀ : i₀ ∈ M := hM_univ.symm ▸ Finset.mem_univ i₀
        have hi₁ : i₁ ∈ M := hM_univ.symm ▸ Finset.mem_univ i₁
        obtain ⟨z₀, hz₀_mem, hz₀_adj⟩ := hallM i₀ hi₀
        obtain ⟨K, hK_cliq, hK_card, _, _, hK_parts⟩ :=
          exists_clique_of_adj_parts hP'_disj hP'_comp hallM hi₀ hz₀_mem hz₀_adj
        obtain ⟨z₁, hz₁_mem, _⟩ := hK_parts i₁ hi₁
        have hi₀₁ : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
        have hadj01 : G.Adj z₀ z₁ := hP'_comp hi₀₁ hz₀_mem hz₁_mem
        have hK_le : #K ≤ G.edgeCliqueNum s(z₀, z₁) := hK_cliq.card_le_edgeCliqueNum fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        have hcl01 := hcl' z₀ z₁ (hy'_pos i₀ z₀ hz₀_mem) (hy'_pos i₁ z₁ hz₁_mem) hadj01
        have hM_card : #M = r := by rw [hM_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hm_pos : 1 ≤ m := adj_parts_nonempty_of_sum_one hy'.1 hP'_disj hP'_supp hAu'
      have hm2 : 2 ≤ m + 1 := by omega
      have hW_edge_le : ∀ i ∈ M, ∀ z ∈ P' i, G.Adj u z →
          W u z ≤ ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1) := by
        intro i hi z hz hadj
        obtain ⟨K, hK_cliq, hK_card, _, _, _⟩ :=
          exists_clique_of_adj_parts hP'_disj hP'_comp hallM hi hz hadj
        have hK_le : #K ≤ G.edgeCliqueNum s(u, z) := hK_cliq.card_le_edgeCliqueNum fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        simpa only [W, edgeCliqueWeightMatrix_apply] using ratio_le_of_le hm2 (hK_card ▸ hK_le)
      let cm : ℝ := ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)
      have hr2_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hr_pos : (0 : ℝ) < r := by linarith
      have hcm_pos : 0 < cm := by
        dsimp only [cm]; push_cast; exact div_pos (by linarith) (by linarith)
      have hAu'_le_cm : ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u ≤
          cm * ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0) := by
        rw [sum_weighted_adj_eq_M_parts G W hy'.1 hP'_disj hP'_supp u, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz ↦ ?_
        split_ifs with hadj
        · exact mul_le_mul_of_nonneg_right (hW_edge_le i hi z hz hadj) (hy'.1 z)
        · simp
      have hsumM_le := sum_M_adj_le G hy'.1 hpart' u M
      have hcm_mul : cm * ((m : ℝ) / (r : ℝ)) = ((m : ℝ) + 1) / (r : ℝ) := by
        dsimp only [cm]; push_cast; field_simp [show (m : ℝ) ≠ 0 by linarith, hr_pos.ne']; ring
      have hm_le_r1 : (m : ℝ) ≤ (r : ℝ) - 1 := by
        have hnat : m ≤ r - 1 := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ r)]; exact_mod_cast hnat
      have hm_eq_r1 : m = r - 1 := by
        have hle1 : ((m : ℝ) + 1) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hsumM_le hcm_pos.le
        have hge1 : 1 ≤ ((m : ℝ) + 1) / (r : ℝ) := by linarith
        have hdiv : ((m : ℝ) + 1) / (r : ℝ) = 1 := le_antisymm hle1 hge1
        rw [div_eq_one_iff_eq hr_pos.ne'] at hdiv
        have hcast : (m : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; linarith
        exact Nat.cast_injective hcast
      have hcm_eq1 : cm * ((m : ℝ) / (r : ℝ)) = 1 := by
        rw [hcm_mul, hm_eq_r1, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        field_simp [hr_pos.ne']; ring
      obtain ⟨_, _, hno_k₀, hall_other, hsumM_eq⟩ := adj_parts_rigidity_of_sum_bound
        hy'.1 hy'_pos hpart' hwk₀ hnadj hm_pos hm_eq_r1 hcm_pos
        (by linarith [hAu', hAu'_le_cm]) hsumM_le hcm_eq1
      have hdiff_cm :
          cm * (∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then y' z else 0)) -
            ((W ⊙ G.adjMatrix ℝ) *ᵥ y') u =
              ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then (cm - W u z) * y' z else 0) := by
        rw [sum_weighted_adj_eq_M_parts G W hy'.1 hP'_disj hP'_supp u, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
      have hdiff_eq0 :
          ∑ i ∈ M, ∑ z ∈ P' i, (if G.Adj u z then (cm - W u z) * y' z else 0) = 0 := by
        rw [← hdiff_cm, hsumM_eq, hcm_eq1, hAu', sub_self]
      have hWuz_eq : ∀ j ∈ M, ∀ z ∈ P' j, G.Adj u z → G.edgeCliqueNum s(u, z) = r := by
        intro j hj z hz hadj
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          Finset.sum_nonneg fun v hv ↦ by
            split_ifs with huv
            · exact mul_nonneg (sub_nonneg.mpr (hW_edge_le i hi v hv huv)) (hy'.1 v)
            · exact le_rfl).mp hdiff_eq0 j hj
        have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦ by
          split_ifs with huv
          · exact mul_nonneg (sub_nonneg.mpr (hW_edge_le j hj v hv huv)) (hy'.1 v)
          · exact le_rfl).mp hj0 z hz
        simp only [hadj, ↓reduceIte] at hz0
        have hsub0 : cm - W u z = 0 := (mul_eq_zero.mp hz0).resolve_right (hy'_pos j z hz).ne'
        have hm1_r : m + 1 = r := by omega
        have hcm_r : cm = (r : ℝ) / ((r : ℝ) - 1) := by dsimp only [cm]; rw [hm1_r]
        have hW_cm : W u z = cm := by linarith
        have hW_eq : (G.edgeCliqueNum s(u, z) : ℝ) / ((G.edgeCliqueNum s(u, z) : ℝ) - 1) =
            (r : ℝ) / ((r : ℝ) - 1) := by
          simpa [W, edgeCliqueWeightMatrix_apply] using hW_cm.trans hcm_r
        exact eq_of_ratio_eq (G.two_le_edgeCliqueNum_of_adj hadj) hr2 hW_eq
      refine ⟨hno_k₀, hall_other, fun a b ha hb hadj ↦ ?_⟩
      by_cases hau : a = u
      · obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp
          (by rw [hP'_supp]; exact (hpos_iff b).mpr ⟨hau ▸ hadj.ne.symm, hb⟩)
        have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ j, b, hbj, hau ▸ hadj⟩
        rw [hau]; exact hWuz_eq j hjM b hbj (hau ▸ hadj)
      · by_cases hbu : b = u
        · obtain ⟨j, haj⟩ := Set.mem_iUnion.mp
            (by rw [hP'_supp]; exact (hpos_iff a).mpr ⟨hau, ha⟩)
          have hjM : j ∈ M :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haj, (hbu ▸ hadj).symm⟩
          rw [hbu, Sym2.eq_swap]; exact hWuz_eq j hjM a haj (hbu ▸ hadj).symm
        · exact hcl' a b ((hpos_iff a).mpr ⟨hau, ha⟩) ((hpos_iff b).mpr ⟨hbu, hb⟩) hadj
  · rintro ⟨r, P, hr2, hP, hcl, hpart⟩
    refine quad_eq_one_of_constant_weight_partition hr2 hx hP hpart fun u v hu hv hadj ↦ ?_
    simp only [edgeCliqueWeightMatrix_apply, hcl u v hu hv hadj]

end EdgeWeightedMS

end Papers.arxiv_2510_26410
