module

public import PaperLib.Combinatorics.Graphing.CycleObstruction
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2512_17071.EliminationNorms

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Elimination of Other Circulations

Formalizes the Gram-projection and elimination contradiction in Section 3.4
(`subsec:no_other_circ`) of Kun–Tóth (`arXiv:2512.17071`):
1. Uniform `ℓ^1`-controlled Gram solvability (`GramBounded`), linear independence, stability
   under entrywise limits (`gramBounded_limit`), and `(ε / 2)`-net projection
   (`exists_net_approx_of_gramBounded`).
2. Vertex potential lifts (`liftVertexPotential`), finite-level potential gradient inner-product
   and norm bounds (`eqn:beta_n_inner_prod`, `lemma:nabla_h_norm`), and `L^2` lifting estimates.
3. Elimination of orthogonal `L^2` circulations (`Theorem thm:finitely_many_circ`:
   `eq_zero_of_mem_circulationSubspace_of_inner_eq_zero`, `circulationSubspace_le_span`,
   `circulationSubspace_eq_span`), together with treeing
   (`isTreeing_of_circulationSubspace_le_span`) and dimension (`finrank_circulationSubspace_eq`)
   corollaries.

Proven under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071

namespace Papers.arxiv_2512_17071

section GramMatrixAndProjection

/-- Uniform solvability with `ℓ^1`-controlled coefficients for a real `r × r` matrix `G_mat`. -/
def GramBounded {r : ℕ} (G_mat : Matrix (Fin r) (Fin r) ℝ) (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → ∀ b : Fin r → ℝ, (∀ i : Fin r, |b i| ≤ δ) →
    ∃ x : Fin r → ℝ, (∀ i : Fin r, ∑ j : Fin r, G_mat i j * x j = b i) ∧
      ∑ j : Fin r, |x j| ≤ C * δ

lemma gramBounded_def {r : ℕ} (G_mat : Matrix (Fin r) (Fin r) ℝ) (C : ℝ) :
    GramBounded G_mat C =
      (∀ δ : ℝ, 0 ≤ δ → ∀ b : Fin r → ℝ, (∀ i : Fin r, |b i| ≤ δ) →
        ∃ x : Fin r → ℝ, (∀ i : Fin r, ∑ j : Fin r, G_mat i j * x j = b i) ∧
          ∑ j : Fin r, |x j| ≤ C * δ) := by rfl

theorem gramBounded_zero_dim (G_mat : Matrix (Fin 0) (Fin 0) ℝ) : GramBounded G_mat 0 :=
  fun _ _ _ _ ↦ ⟨0, fun i ↦ Fin.elim0 i, by simp⟩

theorem gramBounded_of_entry_bound {r : ℕ} (G_mat : Matrix (Fin r) (Fin r) ℝ) (C_row : ℝ)
    (h : ∀ δ : ℝ, 0 ≤ δ → ∀ b : Fin r → ℝ, (∀ i : Fin r, |b i| ≤ δ) →
      ∃ x : Fin r → ℝ, (∀ i : Fin r, ∑ j : Fin r, G_mat i j * x j = b i) ∧
        (∀ j : Fin r, |x j| ≤ C_row * δ)) :
    GramBounded G_mat ((r : ℝ) * C_row) := by
  intro δ hδ b hb
  obtain ⟨x, hsol, hxj⟩ := h δ hδ b hb
  refine ⟨x, hsol, ?_⟩
  calc ∑ j : Fin r, |x j| ≤ ∑ _j : Fin r, C_row * δ := Finset.sum_le_sum fun j _ ↦ hxj j
    _ = (r : ℝ) * C_row * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem gramBounded_of_max_bound {r : ℕ} (hr : 1 ≤ r) (G_mat : Matrix (Fin r) (Fin r) ℝ)
    {C_row : ℝ} (hC : 0 ≤ C_row)
    (h : ∀ b : Fin r → ℝ, ∃ x : Fin r → ℝ,
      (∀ i : Fin r, ∑ j : Fin r, G_mat i j * x j = b i) ∧
      (∀ j : Fin r, |x j| ≤
        C_row * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |b i|))) :
    GramBounded G_mat ((r : ℝ) * C_row) := by
  refine gramBounded_of_entry_bound G_mat C_row fun δ _ b hb ↦ ?_
  obtain ⟨x, hsol, hxj⟩ := h b
  exact ⟨x, hsol, fun j ↦ (hxj j).trans
    (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ ↦ hb i) hC)⟩

theorem linearIndependent_of_gramBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℕ} (v : Fin r → E) {C : ℝ}
    (hG : GramBounded (Matrix.of fun i j : Fin r ↦ @inner ℝ E _ (v i) (v j)) C) :
    LinearIndependent ℝ v := by
  let T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x i ↦ ∑ j : Fin r, @inner ℝ E _ (v i) (v j) * x j
      map_add' := fun x y ↦ by ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hsurj : Function.Surjective T := fun b ↦ by
    let δ : ℝ := ∑ i : Fin r, |b i|
    obtain ⟨x, hx, _⟩ := hG δ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) b fun i ↦
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ i)
    exact ⟨x, funext hx⟩
  have hinj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hsurj
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hTc : T c = 0 := by
    ext i
    have hi : @inner ℝ E _ (v i) (∑ j : Fin r, c j • v j) = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at hi; simp only [real_inner_smul_right] at hi
    simpa [T, mul_comm] using hi
  exact congrFun (hinj (hTc.trans T.map_zero.symm))

private lemma tendsto_finset_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem gramBounded_limit {r : ℕ} (G_mat : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (G_lim : Matrix (Fin r) (Fin r) ℝ)
    (htend : ∀ i j : Fin r, Tendsto (fun m ↦ G_mat m i j) atTop (𝓝 (G_lim i j)))
    {C : ℝ} (_hC : 0 ≤ C) {N₀ : ℕ} (hG : ∀ m : ℕ, N₀ ≤ m → GramBounded (G_mat m) C) :
    GramBounded G_lim C := by
  intro δ hδ b hb
  choose x hx_sol hx_sum using fun k : ℕ ↦ hG (N₀ + k) (Nat.le_add_right N₀ k) δ hδ b hb
  let K : Set (Fin r → ℝ) := Set.univ.pi (fun _ : Fin r ↦ Metric.closedBall (0 : ℝ) (C * δ))
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (C * δ)
  have hx_mem : ∀ k : ℕ, x k ∈ K := fun k j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun m _ ↦ abs_nonneg (x k m)) (Finset.mem_univ j)).trans
      (hx_sum k)
  obtain ⟨x_lim, _, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hx_mem
  have hidx_tend : Tendsto (fun k : ℕ ↦ N₀ + φ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦
      ⟨m, fun k hk ↦ (hk.trans (hφ_mono.id_le k)).trans (Nat.le_add_left (φ k) N₀)⟩
  refine ⟨x_lim, fun i ↦ ?_, ?_⟩
  · have hsum_tend : Tendsto (fun k : ℕ ↦ ∑ j : Fin r, G_mat (N₀ + φ k) i j * x (φ k) j)
        atTop (𝓝 (∑ j : Fin r, G_lim i j * x_lim j)) :=
      tendsto_finset_sum Finset.univ fun j _ ↦
        ((htend i j).comp hidx_tend).mul ((continuous_apply j).tendsto x_lim |>.comp hφ_tend)
    have hconst : (fun k : ℕ ↦ ∑ j : Fin r, G_mat (N₀ + φ k) i j * x (φ k) j) = fun _ ↦ b i :=
      funext fun k ↦ hx_sol (φ k) i
    rw [hconst] at hsum_tend; exact (tendsto_const_nhds_iff.mp hsum_tend).symm
  · have habs_tend : Tendsto (fun k : ℕ ↦ ∑ j : Fin r, |x (φ k) j|) atTop
        (𝓝 (∑ j : Fin r, |x_lim j|)) :=
      tendsto_finset_sum Finset.univ fun j _ ↦
        continuous_abs.continuousAt.tendsto.comp
          ((continuous_apply j).tendsto x_lim |>.comp hφ_tend)
    exact le_of_tendsto habs_tend (Eventually.of_forall fun k ↦ hx_sum (φ k))

private lemma finiteEdgeNorm_neg {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    finiteEdgeNorm H (-f) = finiteEdgeNorm H f := by
  simp [finiteEdgeNorm_def, finiteEdgeNormSq_def, finiteEdgeInner_def]

private lemma finiteEdgeNorm_add_le {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) :
    finiteEdgeNorm H (f + g) ≤ finiteEdgeNorm H f + finiteEdgeNorm H g := by
  have heq : f + g = f - (-g) := by ext q; simp [sub_eq_add_neg]
  rw [heq, ← finiteEdgeNorm_neg H g]; exact finiteEdgeNorm_sub_le H f (-g)

/-- Abstract orthogonal projection + `(ε / 2)`-net approximation (`tex:605-623`):
given a finite-level edge function `γ₀` almost orthogonal to `α_0, ..., α_{r-1}` whose Gram
matrix satisfies `GramBounded`, subtracting the Gram projection yields `γ_perp ⊥ α_i` within
`M_m`, and picking a net element `β ∈ ℬ` within `ε / 2` of `γ_perp` gives `‖β - γ₀‖ < ε`. -/
theorem exists_net_approx_of_gramBounded {V : Type*} [Fintype V] (H : SimpleGraph V)
    {r : ℕ} (α : Fin r → V × V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hα_symm : ∀ i : Fin r, ∀ u v : V, H.Adj u v → α i (v, u) = -α i (u, v))
    (hα_bound : ∀ i : Fin r, ∀ u v : V, H.Adj u v → |α i (u, v)| ≤ M)
    {C_gram : ℝ}
    (hG : GramBounded (Matrix.of fun i j : Fin r ↦ finiteEdgeInner H (α i) (α j)) C_gram)
    (γ₀ : V × V → ℝ) (hγ₀_symm : ∀ u v : V, H.Adj u v → γ₀ (v, u) = -γ₀ (u, v))
    {ε δ M_m : ℝ} (hδ : 0 ≤ δ) (hCδM : C_gram * δ * M < ε / 2)
    (hb : ∀ i : Fin r, |finiteEdgeInner H γ₀ (α i)| ≤ δ)
    (hγ₀_bound : finiteEdgeSupNorm H γ₀ + C_gram * δ * M ≤ M_m)
    (ℬ : Set (V × V → ℝ))
    (hℬ_bound : ∀ β ∈ ℬ, ∀ u v : V, H.Adj u v → |β (u, v)| ≤ M_m)
    (hnet : ∀ w : V × V → ℝ,
      (∀ u v : V, H.Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin r, finiteEdgeInner H (α i) w = 0) →
      (∀ u v : V, H.Adj u v → |w (u, v)| ≤ M_m) →
      ∃ β ∈ ℬ, finiteEdgeNorm H (β - w) < ε / 2) :
    ∃ β ∈ ℬ, (∀ u v : V, H.Adj u v → |β (u, v)| ≤ M_m) ∧ finiteEdgeNorm H (β - γ₀) < ε := by
  obtain ⟨x, hx_sol, hx_sum⟩ := hG δ hδ (fun i ↦ finiteEdgeInner H γ₀ (α i)) hb
  let γ_perp : V × V → ℝ := fun q ↦ γ₀ q - ∑ j : Fin r, x j * α j q
  have hγ_perp_symm : ∀ u v : V, H.Adj u v → γ_perp (v, u) = -γ_perp (u, v) := fun u v huv ↦ by
    simp only [γ_perp, hγ₀_symm u v huv, hα_symm _ u v huv, mul_neg, Finset.sum_neg_distrib]; ring
  have hγ_perp_orth : ∀ i : Fin r, finiteEdgeInner H (α i) γ_perp = 0 := fun i ↦ by
    have heq : γ_perp = γ₀ - ∑ j : Fin r, x j • α j := by
      ext q; simp [γ_perp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [finiteEdgeInner_comm, heq, sub_eq_add_neg, finiteEdgeInner_add_left]
    have hsum_inner : finiteEdgeInner H (-(∑ j : Fin r, x j • α j)) (α i) =
        -(∑ j : Fin r, finiteEdgeInner H (α i) (α j) * x j) := by
      have hneg : -(∑ j : Fin r, x j • α j) = ∑ j : Fin r, (-x j) • α j := by
        ext q; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib]
      rw [hneg]
      let u : Finset (Fin r) := Finset.univ
      change finiteEdgeInner H (∑ j ∈ u, (-x j) • α j) (α i) =
        -(∑ j ∈ u, finiteEdgeInner H (α i) (α j) * x j)
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, finiteEdgeInner_add_left,
          finiteEdgeInner_smul_left, ih, finiteEdgeInner_comm H (α a) (α i)]; ring
    rw [hsum_inner]
    have hsol_i : ∑ j : Fin r, finiteEdgeInner H (α i) (α j) * x j = finiteEdgeInner H γ₀ (α i) :=
      hx_sol i
    linarith
  have hγ_perp_bound : ∀ u v : V, H.Adj u v → |γ_perp (u, v)| ≤ M_m := fun u v huv ↦ by
    have hsum_abs : |∑ j : Fin r, x j * α j (u, v)| ≤ C_gram * δ * M := by
      calc |∑ j : Fin r, x j * α j (u, v)|
          ≤ ∑ j : Fin r, |x j * α j (u, v)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin r, |x j| * M := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hα_bound j u v huv) (abs_nonneg _)
        _ = (∑ j : Fin r, |x j|) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ (C_gram * δ) * M := mul_le_mul_of_nonneg_right hx_sum hM
    calc |γ_perp (u, v)| ≤ |γ₀ (u, v)| + |∑ j : Fin r, x j * α j (u, v)| := abs_sub _ _
      _ ≤ finiteEdgeSupNorm H γ₀ + C_gram * δ * M :=
          add_le_add (abs_le_finiteEdgeSupNorm H γ₀ huv) hsum_abs
      _ ≤ M_m := hγ₀_bound
  have hdist1 : finiteEdgeNorm H (γ_perp - γ₀) < ε / 2 := by
    have hdiff : γ_perp - γ₀ = -(∑ j : Fin r, x j • α j) := by
      ext q; simp [γ_perp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have htri : ∀ s : Finset (Fin r),
        finiteEdgeNorm H (∑ j ∈ s, x j • α j) ≤ ∑ j ∈ s, |x j| * finiteEdgeNorm H (α j) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [finiteEdgeNorm_def, finiteEdgeNormSq_def]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine (finiteEdgeNorm_add_le H (x a • α a) (∑ j ∈ s, x j • α j)).trans ?_
        have hsmul : finiteEdgeNorm H (x a • α a) = |x a| * finiteEdgeNorm H (α a) := by
          simp only [finiteEdgeNorm_def, finiteEdgeNormSq_def, finiteEdgeInner_smul_left,
            finiteEdgeInner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq_eq_abs]
        rw [hsmul]; exact add_le_add_right ih _
    rw [hdiff, finiteEdgeNorm_neg]
    calc finiteEdgeNorm H (∑ j : Fin r, x j • α j)
        ≤ ∑ j : Fin r, |x j| * finiteEdgeNorm H (α j) := htri Finset.univ
      _ ≤ ∑ j : Fin r, |x j| * M := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            ((finiteEdgeNorm_le_finiteEdgeSupNorm H (α j)).trans
              ((finiteEdgeSupNorm_le_iff hM).mpr (hα_bound j))) (abs_nonneg _)
      _ = (∑ j : Fin r, |x j|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ C_gram * δ * M := mul_le_mul_of_nonneg_right hx_sum hM
      _ < ε / 2 := hCδM
  obtain ⟨β, hβ_mem, hβ_net⟩ := hnet γ_perp hγ_perp_symm hγ_perp_orth hγ_perp_bound
  refine ⟨β, hβ_mem, hℬ_bound β hβ_mem, ?_⟩
  rw [show β - γ₀ = (β - γ_perp) + (γ_perp - γ₀) by ext q; simp]
  calc finiteEdgeNorm H ((β - γ_perp) + (γ_perp - γ₀))
      ≤ finiteEdgeNorm H (β - γ_perp) + finiteEdgeNorm H (γ_perp - γ₀) :=
        finiteEdgeNorm_add_le H _ _
    _ < ε / 2 + ε / 2 := add_lt_add hβ_net hdist1
    _ = ε := add_halves ε

end GramMatrixAndProjection

section PotentialLiftAndElimination

/-- Lift a finite-level vertex potential `h_β : V (m + 1) → ℝ` to `InvLimVert V f` via
`h x = h_β (x.1 (m + 1))` (`tex:625`). -/
def liftVertexPotential {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (h_β : V (m + 1) → ℝ) (x : InvLimVert V f) : ℝ :=
  h_β (x.1 (m + 1))

lemma liftVertexPotential_def {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (h_β : V (m + 1) → ℝ) :
    liftVertexPotential f m h_β = fun x : InvLimVert V f ↦ h_β (x.1 (m + 1)) := by rfl

@[simp, grind =] lemma liftVertexPotential_apply {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (h_β : V (m + 1) → ℝ) (x : InvLimVert V f) :
    liftVertexPotential f m h_β x = h_β (x.1 (m + 1)) := by rfl

lemma measurable_liftVertexPotential {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)]
    (f : ∀ n, V (n + 1) → V n) (m : ℕ) (h_β : V (m + 1) → ℝ) :
    Measurable (liftVertexPotential f m h_β) :=
  (Measurable.of_discrete (f := h_β)).comp (Topology.DirectedInverseLimit.measurable_proj (m + 1))

lemma abs_liftVertexPotential_le {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (h_β : V (m + 1) → ℝ) {B : ℝ} (hB : ∀ u : V (m + 1), |h_β u| ≤ B) (x : InvLimVert V f) :
    |liftVertexPotential f m h_β x| ≤ B :=
  hB (x.1 (m + 1))

lemma gradPotential_liftVertexPotential_eq_liftEdgeFun {V : ℕ → Type*}
    (f : ∀ n, V (n + 1) → V n) (m : ℕ) (h_β : V (m + 1) → ℝ) :
    SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β) =
      liftEdgeFun f (m + 1) (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) := by
  ext p; simp only [SimpleGraph.Graphing.gradPotential_def, liftEdgeFun_apply,
    liftVertexPotential_apply]

lemma abs_gradPotential_liftVertexPotential_le {V : ℕ → Type*}
    {G : ∀ n, SimpleGraph (V n)} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (h_β : V (m + 1) → ℝ) {M_m : ℝ}
    (hgrad : ∀ u v : V (m + 1), (G (m + 1)).Adj u v → |h_β v - h_β u| ≤ M_m)
    {p : InvLimVert V f × InvLimVert V f} (hp : p ∈ (invLimGraph G f).adjSet) :
    |SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β) p| ≤ M_m := by
  rw [gradPotential_liftVertexPotential_eq_liftEdgeFun, liftEdgeFun_apply]
  exact hgrad _ _ ((invLimGraph_adj G f).mp hp (m + 1))

section PotentialEstimates

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

/-- Combined finite-level inner-product lower bound (`eqn:beta_n_inner_prod`, `tex:629-630`)
and gradient norm-squared upper bound (`lemma:nabla_h_norm`, `tex:634-638`) on `G (m + 1)`. -/
theorem finiteEdge_pullback_grad_inner_and_normSq {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (m : ℕ) [Nonempty (V (m + 1))] (U_m : Set (V (m + 1))) {θ_m : ℝ}
    (hU : ((U_m).ncard : ℝ) / (Fintype.card (V (m + 1)) : ℝ) ≤ θ_m)
    (β_m : V m × V m → ℝ) {M_m : ℝ} (hM_m : 0 ≤ M_m)
    (hβ_bound : ∀ u v : V m, (G m).Adj u v → |β_m (u, v)| ≤ M_m) (h_β : V (m + 1) → ℝ)
    (hh_grad_bound : ∀ u v : V (m + 1), (G (m + 1)).Adj u v → |h_β v - h_β u| ≤ M_m)
    (hh_V0 : ∀ u v : V (m + 1), (G (m + 1)).Adj u v → u ∉ U_m → v ∉ U_m →
      h_β v - h_β u = β_m (f m u, f m v)) :
    (finiteEdgeNorm (G m) β_m) ^ 2 - 4 * θ_m * M_m ^ 2 ≤
        finiteEdgeInner (G (m + 1)) (fun q : V (m + 1) × V (m + 1) ↦ β_m (f m q.1, f m q.2))
          (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) ∧
      finiteEdgeNormSq (G (m + 1)) (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) ≤
        (finiteEdgeNorm (G m) β_m) ^ 2 + 2 * θ_m * M_m ^ 2 := by
  let β_pull : V (m + 1) × V (m + 1) → ℝ := fun q ↦ β_m (f m q.1, f m q.2)
  let grad_h : V (m + 1) × V (m + 1) → ℝ := fun q ↦ h_β q.2 - h_β q.1
  have hβ_pull_bound : ∀ u v : V (m + 1), (G (m + 1)).Adj u v → |β_pull (u, v)| ≤ M_m :=
    fun u v huv ↦ hβ_bound (f m u) (f m v) (isDProperSeq_hom hprop m u v huv)
  have hpull_sq : finiteEdgeNormSq (G (m + 1)) β_pull = (finiteEdgeNorm (G m) β_m) ^ 2 := by
    rw [finiteEdgeNorm_sq]
    simpa only [β_pull, bondSeq_succ_self] using finiteEdgeNormSq_pullback hprop (Nat.le_succ m) β_m
  refine ⟨?_, ?_⟩
  · have hdiff := abs_finiteEdgeInner_sub_le_of_eq_outside (G (m + 1))
      (isDProperSeq_reg hprop (m + 1)) hd U_m hU β_pull β_pull grad_h β_pull hM_m hM_m
      (fun u v huv hu hv ↦ ⟨rfl, hh_V0 u v huv hu hv⟩)
      hβ_pull_bound hβ_pull_bound hh_grad_bound hβ_pull_bound
    rw [← finiteEdgeNormSq_def, hpull_sq] at hdiff
    have hsub := (abs_le.mp hdiff).1
    linarith [show 4 * θ_m * M_m * M_m = 4 * θ_m * M_m ^ 2 by ring]
  · have hdiff := abs_finiteEdgeNormSq_sub_le_of_eq_outside (G (m + 1))
      (isDProperSeq_reg hprop (m + 1)) hd U_m hU grad_h β_pull hM_m hh_V0 hh_grad_bound
      hβ_pull_bound
    have h1 := (le_abs_self _).trans hdiff
    linarith

/-- Strict `1 - 4 * ε` inner-product lower bound (`eqn:beta_n_inner_prod`, `tex:630`) and
`1 + 3 * ε` gradient norm upper bound (`lemma:nabla_h_norm`, `tex:634`) when
`|‖β_m‖ - 1| < 2 * ε` (`0 < ε < 1 / 2`) and `θ_m ≤ ε ^ 2 / M_m ^ 2`. -/
theorem one_sub_four_mul_lt_and_grad_norm_lt {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (β_m : V₀ × V₀ → ℝ)
    (grad_h : V₁ × V₁ → ℝ) (inner_val : ℝ) {θ_m M_m ε : ℝ}
    (hM_m : 0 < M_m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hβ_norm : |finiteEdgeNorm G₀ β_m - 1| < 2 * ε) (hθ_bound : θ_m ≤ ε ^ 2 / M_m ^ 2)
    (hge : (finiteEdgeNorm G₀ β_m) ^ 2 - 4 * θ_m * M_m ^ 2 ≤ inner_val)
    (hle : finiteEdgeNormSq G₁ grad_h ≤ (finiteEdgeNorm G₀ β_m) ^ 2 + 2 * θ_m * M_m ^ 2) :
    1 - 4 * ε < inner_val ∧ finiteEdgeNorm G₁ grad_h < 1 + 3 * ε := by
  have hθM : θ_m * M_m ^ 2 ≤ ε ^ 2 := by rwa [le_div_iff₀ (sq_pos_of_pos hM_m)] at hθ_bound
  have hlo : 1 - 2 * ε < finiteEdgeNorm G₀ β_m := by linarith [(abs_lt.mp hβ_norm).1]
  have hhi : finiteEdgeNorm G₀ β_m < 1 + 2 * ε := by linarith [(abs_lt.mp hβ_norm).2]
  have hsq_lo : (1 - 2 * ε) ^ 2 < (finiteEdgeNorm G₀ β_m) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact hlo)
  have hsq_hi : (finiteEdgeNorm G₀ β_m) ^ 2 < (1 + 2 * ε) ^ 2 := by
    refine sq_lt_sq.mpr ?_
    rw [finiteEdgeNorm_def, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith)]
    rwa [← finiteEdgeNorm_def]
  refine ⟨by linarith [show (1 - 2 * ε) ^ 2 = 1 - 4 * ε + 4 * ε ^ 2 by ring], ?_⟩
  rw [finiteEdgeNorm_def]
  exact Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith [sq_pos_of_pos hε0])

/-- Lift a finite-level inner-product lower bound `c < ⟨β_m ∘ f_m, ∇h_{β_m}⟩` to
`L^2(invLimEdgeMeasure)`. -/
theorem lt_inner_liftEdgeFun_gradPotential {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (β_m : V m × V m → ℝ) (h_β : V (m + 1) → ℝ) {c : ℝ}
    (hinner : c < finiteEdgeInner (G (m + 1))
      (fun q : V (m + 1) × V (m + 1) ↦ β_m (f m q.1, f m q.2))
      (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1)) :
    c < @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
      ((memLp_liftEdgeFun G f hprop m β_m 2).toLp (liftEdgeFun f m β_m))
      ((by rw [gradPotential_liftVertexPotential_eq_liftEdgeFun]
           exact memLp_liftEdgeFun G f hprop (m + 1)
             (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) 2 :
        MemLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β)) 2
          (invLimEdgeMeasure G f hprop)).toLp
            (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β))) := by
  let β_pull : V (m + 1) × V (m + 1) → ℝ := fun q ↦ β_m (f m q.1, f m q.2)
  let grad_h : V (m + 1) × V (m + 1) → ℝ := fun q ↦ h_β q.2 - h_β q.1
  have hmem : MemLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β)) 2
      (invLimEdgeMeasure G f hprop) := by
    rw [gradPotential_liftVertexPotential_eq_liftEdgeFun]
    exact memLp_liftEdgeFun G f hprop (m + 1) grad_h 2
  have hinner_eq :
      @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
        ((memLp_liftEdgeFun G f hprop m β_m 2).toLp (liftEdgeFun f m β_m))
        (hmem.toLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β))) =
      finiteEdgeInner (G (m + 1)) β_pull grad_h := by
    rw [← inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop (m + 1) β_pull grad_h]
    congr 1
    · refine Lp.ext ?_
      filter_upwards [(memLp_liftEdgeFun G f hprop m β_m 2).coeFn_toLp,
        (memLp_liftEdgeFun G f hprop (m + 1) β_pull 2).coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, liftEdgeFun_comp_bond f (Nat.le_succ m)]
      simp only [β_pull, bondSeq_succ_self]
    · refine Lp.ext ?_
      filter_upwards [hmem.coeFn_toLp,
        (memLp_liftEdgeFun G f hprop (m + 1) grad_h 2).coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, gradPotential_liftVertexPotential_eq_liftEdgeFun]
  rwa [hinner_eq]

/-- Lift a finite-level gradient norm bound `‖∇h_{β_m}‖ < C` to `L^2(invLimEdgeMeasure)`. -/
theorem norm_gradPotential_liftVertexPotential_lt_of_finiteEdgeNorm_lt {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (h_β : V (m + 1) → ℝ) {C : ℝ}
    (hnorm : finiteEdgeNorm (G (m + 1)) (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) < C) :
    ‖(by rw [gradPotential_liftVertexPotential_eq_liftEdgeFun]
         exact memLp_liftEdgeFun G f hprop (m + 1)
           (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) 2 :
      MemLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β)) 2
        (invLimEdgeMeasure G f hprop)).toLp
          (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β))‖ < C := by
  let grad_h : V (m + 1) × V (m + 1) → ℝ := fun q ↦ h_β q.2 - h_β q.1
  have hmem : MemLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β)) 2
      (invLimEdgeMeasure G f hprop) := by
    rw [gradPotential_liftVertexPotential_eq_liftEdgeFun]
    exact memLp_liftEdgeFun G f hprop (m + 1) grad_h 2
  have heq : hmem.toLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β)) =
      (memLp_liftEdgeFun G f hprop (m + 1) grad_h 2).toLp (liftEdgeFun f (m + 1) grad_h) := by
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp,
      (memLp_liftEdgeFun G f hprop (m + 1) grad_h 2).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, gradPotential_liftVertexPotential_eq_liftEdgeFun]
  rwa [heq, norm_toLp_liftEdgeFun_eq_finiteEdgeNorm]

/-- Polynomial positivity `(1 - 4 * ε) - 2 * ε * (1 + 3 * ε) = 1 - 6 * ε - 6 * ε ^ 2 > 0`
for `0 < ε < (√15 - 3) / 6` (`tex:656-657`). -/
lemma elimination_poly_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (Real.sqrt 15 - 3) / 6) :
    0 < (1 - 4 * ε) - ε * (1 + 3 * ε) - ε * (1 + 3 * ε) := by
  have h1 : 6 * ε + 3 < Real.sqrt 15 := by linarith
  have hsq : (6 * ε + 3) ^ 2 < 15 := by
    calc (6 * ε + 3) ^ 2 < (Real.sqrt 15) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by positivity)]; exact h1)
      _ = 15 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Final inner-product positivity (`tex:642-657`): combining `⟪β_m, ∇h⟫ > 1 - 4 * ε`,
`‖γ_n - β_m‖ < ε`, `‖γ - γ_n‖ < ε`, and `‖∇h‖ < 1 + 3 * ε` for `0 < ε < (√15 - 3) / 6`
yields `0 < ⟪γ, ∇h⟫`. -/
theorem inner_gradPotential_pos_of_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ γ_n β_m grad_h : E} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (Real.sqrt 15 - 3) / 6)
    (hβ_grad : 1 - 4 * ε < @inner ℝ E _ β_m grad_h)
    (hγn_β : ‖γ_n - β_m‖ < ε) (hγ_γn : ‖γ - γ_n‖ < ε)
    (hgrad_norm : ‖grad_h‖ < 1 + 3 * ε) :
    0 < @inner ℝ E _ γ grad_h := by
  have hdecomp : @inner ℝ E _ γ grad_h =
      @inner ℝ E _ β_m grad_h + @inner ℝ E _ (γ_n - β_m) grad_h +
        @inner ℝ E _ (γ - γ_n) grad_h := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  have hgrad_pos : 0 < 1 + 3 * ε := by linarith
  have h1 : |@inner ℝ E _ (γ_n - β_m) grad_h| ≤ ε * (1 + 3 * ε) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hγn_β.le hgrad_norm.le (norm_nonneg _) hε0.le)
  have h2 : |@inner ℝ E _ (γ - γ_n) grad_h| ≤ ε * (1 + 3 * ε) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hγ_γn.le hgrad_norm.le (norm_nonneg _) hε0.le)
  have hlo1 : -(ε * (1 + 3 * ε)) ≤ @inner ℝ E _ (γ_n - β_m) grad_h := (abs_le.mp h1).1
  have hlo2 : -(ε * (1 + 3 * ε)) ≤ @inner ℝ E _ (γ - γ_n) grad_h := (abs_le.mp h2).1
  have hpoly := elimination_poly_pos hε0 hε1
  linarith

lemma memLp_stabilizedEdgeLimit_edgeMeasure (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (α : ∀ n, V n × V n → ℝ) {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (p : ℝ≥0∞) :
    MemLp (stabilizedEdgeLimit f α) p
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure := by
  rw [invLimGraphing_edgeMeasure_eq hprop hd hsumm_bij]
  exact memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound p

private lemma mem_circulationSubspace_of_ae_eq_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    (hcirc : ∀ n : ℕ, IsFiniteCirculation (G n) (α n))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (g : Lp ℝ 2 (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (hg : (g : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure]
      stabilizedEdgeLimit f α) :
    g ∈ (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  rw [𝒢.mem_circulationSubspace_iff]
  have hcirc_i :=
    isCirculation_stabilizedEdgeLimit hprop hd hsumm_bij α U hsumm_U hstab hbound hcirc
  refine 𝒢.isCirculation_iff.mpr ⟨Lp.aestronglyMeasurable _, (Lp.memLp _).integrable one_le_two,
    ?_, ?_⟩
  · have hmp : MeasurePreserving Prod.swap 𝒢.edgeMeasure 𝒢.edgeMeasure :=
      ⟨measurable_swap, 𝒢.edgeMeasure_map_swap⟩
    filter_upwards [hg, hmp.quasiMeasurePreserving.ae_eq_comp hg, hcirc_i.2.2.1] with p hp1 hp2 hp3
    change g p.swap = -(g p); simp only [Function.comp_apply] at hp2; rw [hp1, hp2, hp3]
  · filter_upwards [𝒢.vertexSum_congr_ae_edgeMeasure hg, hcirc_i.2.2.2] with x hx1 hx2
    exact hx1.trans hx2

private lemma eq_zero_of_isCirculation_aux {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (μ : Measure (InvLimVert V f × InvLimVert V f)) (hμ : μ = invLimEdgeMeasure G f hprop)
    {k : ℕ} (α : Fin k → ∀ n, V n × V n → ℝ) (U_α : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U_α : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U_α i n)).toReal))
    (hα_stab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U_α i n → v ∉ U_α i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    (hα_symm : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → α i n (v, u) = -α i n (u, v))
    {M : ℝ} (hM : 0 ≤ M) (hα_bound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    {C_gram : ℝ} (hC_gram : 0 ≤ C_gram)
    (hGram : ∀ᶠ n : ℕ in atTop,
      GramBounded (Matrix.of fun i j : Fin k ↦ finiteEdgeInner (G n) (α i n) (α j n)) C_gram)
    (ℬ : ∀ n, Set (V n × V n → ℝ))
    {M_seq K_seq : ℕ → ℝ} (hM_pos : ∀ n, 0 < M_seq n) (hM_tend : Tendsto M_seq atTop atTop)
    (hℬ_bound : ∀ n, ∀ β ∈ ℬ n, ∀ u v : V n, (G n).Adj u v → |β (u, v)| ≤ M_seq n)
    (hℬ_net : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ w : V n × V n → ℝ,
      (∀ u v : V n, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin k, finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v : V n, (G n).Adj u v → |w (u, v)| ≤ M_seq n) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < η)
    (U_bdry : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU_bdry : ∀ n, ((U_bdry n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hθM : Tendsto (fun n : ℕ ↦ θ n * (M_seq n) ^ 2) atTop (𝓝 0))
    (hext : ∀ n, ∀ β ∈ ℬ n, ∃ h_β : V (n + 1) → ℝ,
      (∀ u : V (n + 1), |h_β u| ≤ K_seq n * M_seq n) ∧
      (∀ u v : V (n + 1), (G (n + 1)).Adj u v → |h_β v - h_β u| ≤ M_seq n) ∧
      (∀ u v : V (n + 1), (G (n + 1)).Adj u v → u ∉ U_bdry n → v ∉ U_bdry n →
        h_β v - h_β u = β (f n u, f n v)))
    (α_lim : Fin k → Lp ℝ 2 μ)
    (hα_lim : ∀ i : Fin k, (α_lim i : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[μ]
      stabilizedEdgeLimit f (α i))
    {γ : Lp ℝ 2 μ}
    (hγ_anti : ∀ᵐ p ∂μ, (γ : InvLimVert V f × InvLimVert V f → ℝ) p.swap =
      -(γ : InvLimVert V f × InvLimVert V f → ℝ) p)
    (hγ_grad : ∀ (h : InvLimVert V f → ℝ) (_hh : Measurable h) {C : ℝ} (_hC : ∀ x, |h x| ≤ C)
      (hm : MemLp (SimpleGraph.Graphing.gradPotential h) 2 μ),
      @inner ℝ (Lp ℝ 2 μ) _ γ (hm.toLp (SimpleGraph.Graphing.gradPotential h)) = 0)
    (horth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2 μ) _ γ (α_lim i) = 0) : γ = 0 := by
  subst hμ
  let η := invLimEdgeMeasure G f hprop
  by_contra hγ_ne
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
  let γ₁ : Lp ℝ 2 η := ‖γ‖⁻¹ • γ
  have hγ₁_norm : ‖γ₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ_pos), inv_mul_cancel₀ hγ_pos.ne']
  have hγ₁_anti : ∀ᵐ p ∂η, (γ₁ : InvLimVert V f × InvLimVert V f → ℝ) p.swap =
      -(γ₁ : InvLimVert V f × InvLimVert V f → ℝ) p := by
    have hmp : MeasurePreserving Prod.swap η η :=
      ⟨measurable_swap, invLimEdgeMeasure_map_swap G f hprop⟩
    filter_upwards [Lp.coeFn_smul ‖γ‖⁻¹ γ,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul ‖γ‖⁻¹ γ), hγ_anti] with p hp1 hp2 hp3
    change (‖γ‖⁻¹ • γ) p.swap = -((‖γ‖⁻¹ • γ) p); simp only [Function.comp_apply] at hp2
    rw [hp1, hp2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp3, mul_neg]
  have hγ₁_grad : ∀ (h : InvLimVert V f → ℝ) (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C)
      (hm : MemLp (SimpleGraph.Graphing.gradPotential h) 2 η),
      @inner ℝ (Lp ℝ 2 η) _ γ₁ (hm.toLp (SimpleGraph.Graphing.gradPotential h)) = 0 :=
    fun h hh _ hC hm ↦ by
      rw [real_inner_smul_left, hγ_grad h hh hC hm, mul_zero]
  have hα_lim_eq : ∀ i : Fin k, α_lim i =
      (memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hα_bound i) 2).toLp
        (stabilizedEdgeLimit f (α i)) := fun i ↦
    Lp.ext ((hα_lim i).trans
      (memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hα_bound i) 2).coeFn_toLp.symm)
  have hγ₁_orth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2 η) _ γ₁
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hα_bound i) 2).toLp
        (stabilizedEdgeLimit f (α i))) = 0 := fun i ↦ by
    rw [← hα_lim_eq i, real_inner_smul_left, horth i, mul_zero]
  let ε : ℝ := 1 / 8
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < 1 / 2 := by norm_num
  have hε_sqrt : ε < (Real.sqrt 15 - 3) / 6 := by
    have h15 : (3 + 6 * (1 / 8 : ℝ)) ^ 2 < (Real.sqrt 15) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : 3 + 6 * (1 / 8 : ℝ) < Real.sqrt 15 := by nlinarith [Real.sqrt_nonneg 15]
    dsimp only [ε]; linarith
  let δ : ℝ := (ε / 4) / ((C_gram + 1) * (M + 1))
  have hδ0 : 0 < δ := by positivity
  have hCδM : C_gram * δ * M < ε / 2 := by
    have h1 : (C_gram + 1) * δ * (M + 1) = ε / 4 := by
      dsimp only [δ]; field_simp [(by positivity : (C_gram + 1) * (M + 1) ≠ 0)]
    nlinarith
  have hCδM_M : C_gram * δ * M ≤ (ε / 2) * M := by
    have h2 : (C_gram + 1) * δ = (ε / 4) / (M + 1) := by
      dsimp only [δ]; field_simp [(by positivity : C_gram + 1 ≠ 0), (by positivity : M + 1 ≠ 0)]
    have h1 : (C_gram + 1) * δ ≤ ε / 2 := by rw [h2, div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hθM_ev : ∀ᶠ m : ℕ in atTop, θ m * (M_seq m) ^ 2 ≤ ε ^ 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hθM (ε ^ 2) (sq_pos_of_pos hε0)
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hdist := hN m hm; rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  obtain ⟨n, m, hnm, _, ⟨hGram_m, hℬ_net_m, hθM_m⟩, hγn_eps, hγ_n_m_orth, hm_sup_m⟩ :=
    exists_level_approx_pullback_bounds_eventually hprop γ₁ α U_α hsumm_U_α hα_stab hM hα_bound
      hγ₁_orth hε0 hδ0 hM_tend (hGram.and ((hℬ_net (half_pos hε0)).and hθM_ev))
  let γ_n_lp : Lp ℝ 2 η := (memLp_edgeCondExp G f hprop γ₁ n 2).toLp (edgeCondExp G f hprop γ₁ n)
  let γ_n_m : V m × V m → ℝ := fun q ↦
    levelCondExp G f hprop γ₁ n (bondSeq f hnm q.1, bondSeq f hnm q.2)
  have hγ_n_m_symm : ∀ u v : V m, (G m).Adj u v → γ_n_m (v, u) = -γ_n_m (u, v) := fun u v _ ↦
    levelCondExp_pullback_antisymm hprop (Lp.aestronglyMeasurable γ₁) hγ₁_anti hnm u v
  obtain ⟨β_m, hβ_mem, hβ_bound, hβ_dist⟩ := exists_net_approx_of_gramBounded (G m)
    (fun i ↦ α i m) hM (fun i ↦ hα_symm i m) (fun i ↦ hα_bound i m) hGram_m γ_n_m hγ_n_m_symm
    hδ0.le hCδM hγ_n_m_orth (by linarith) (ℬ m) (hℬ_bound m) hℬ_net_m
  let β_lp : Lp ℝ 2 η := (memLp_liftEdgeFun G f hprop m β_m 2).toLp (liftEdgeFun f m β_m)
  have hγn_β_lp : ‖γ_n_lp - β_lp‖ < ε := by
    have hdiff : γ_n_lp - β_lp =
        (memLp_liftEdgeFun G f hprop m (γ_n_m - β_m) 2).toLp (liftEdgeFun f m (γ_n_m - β_m)) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub γ_n_lp β_lp,
        (memLp_edgeCondExp G f hprop γ₁ n 2).coeFn_toLp,
        (memLp_liftEdgeFun G f hprop m β_m 2).coeFn_toLp,
        (memLp_liftEdgeFun G f hprop m (γ_n_m - β_m) 2).coeFn_toLp] with p h1 h2 h3 h4
      rw [h1]; dsimp only [γ_n_lp, β_lp]
      rw [Pi.sub_apply, h2, h3, h4, edgeCondExp_apply, liftEdgeFun_sub, Pi.sub_apply,
        liftEdgeFun_apply, liftEdgeFun_apply]
      simp [γ_n_m, p.1.bond hnm, p.2.bond hnm]
    rw [hdiff, norm_toLp_liftEdgeFun_eq_finiteEdgeNorm,
      show γ_n_m - β_m = -(β_m - γ_n_m) by ext q; simp, finiteEdgeNorm_neg]
    exact hβ_dist
  have hβ_norm : |finiteEdgeNorm (G m) β_m - 1| < 2 * ε := by
    rw [← norm_toLp_liftEdgeFun_eq_finiteEdgeNorm G f hprop m β_m, ← hγ₁_norm]
    calc |‖β_lp‖ - ‖γ₁‖| ≤ ‖β_lp - γ₁‖ := abs_norm_sub_norm_le β_lp γ₁
      _ = ‖γ₁ - β_lp‖ := norm_sub_rev β_lp γ₁
      _ ≤ ‖γ₁ - γ_n_lp‖ + ‖γ_n_lp - β_lp‖ := norm_sub_le_norm_sub_add_norm_sub γ₁ γ_n_lp β_lp
      _ < ε + ε := add_lt_add hγn_eps hγn_β_lp
      _ = 2 * ε := by ring
  obtain ⟨h_β, hh_bound, hh_grad_bound, hh_V0⟩ := hext m β_m hβ_mem
  have hθ_m_le : θ m ≤ ε ^ 2 / (M_seq m) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos (hM_pos m))).mpr hθM_m
  let h : InvLimVert V f → ℝ := liftVertexPotential f m h_β
  let grad_h : V (m + 1) × V (m + 1) → ℝ := fun q ↦ h_β q.2 - h_β q.1
  have hmem_grad : MemLp (SimpleGraph.Graphing.gradPotential h) 2 η := by
    rw [gradPotential_liftVertexPotential_eq_liftEdgeFun]
    exact memLp_liftEdgeFun G f hprop (m + 1) grad_h 2
  let grad_h_lp : Lp ℝ 2 η := hmem_grad.toLp (SimpleGraph.Graphing.gradPotential h)
  obtain ⟨hge_f, hle_f⟩ := finiteEdge_pullback_grad_inner_and_normSq hprop hd m (U_bdry m)
    (hU_bdry m) β_m (hM_pos m).le hβ_bound h_β hh_grad_bound hh_V0
  obtain ⟨hinner_lt, hnorm_lt⟩ := one_sub_four_mul_lt_and_grad_norm_lt (G m) (G (m + 1)) β_m
    grad_h _ (hM_pos m) hε0 hε1 hβ_norm hθ_m_le hge_f hle_f
  have hβ_grad_pos : 1 - 4 * ε < @inner ℝ (Lp ℝ 2 η) _ β_lp grad_h_lp :=
    lt_inner_liftEdgeFun_gradPotential hprop m β_m h_β hinner_lt
  have hgrad_norm : ‖grad_h_lp‖ < 1 + 3 * ε :=
    norm_gradPotential_liftVertexPotential_lt_of_finiteEdgeNorm_lt hprop m h_β hnorm_lt
  have hpos := inner_gradPotential_pos_of_approx hε0 hε_sqrt hβ_grad_pos hγn_β_lp hγn_eps hgrad_norm
  have hzero := hγ₁_grad h (measurable_liftVertexPotential f m h_β)
    (abs_liftVertexPotential_le f m h_β hh_bound) hmem_grad
  linarith

/-- Elimination of orthogonal `L^2` circulations (`Theorem thm:finitely_many_circ`,
`tex:642-659`): if `γ ∈ 𝒢.circulationSubspace` is orthogonal in `L^2(𝒢.edgeMeasure)` to all
`α_lim i` (`i : Fin k`), then `γ = 0`. -/
theorem eq_zero_of_mem_circulationSubspace_of_inner_eq_zero {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    {k : ℕ} (α : Fin k → ∀ n, V n × V n → ℝ) (U_α : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U_α : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U_α i n)).toReal))
    (hα_stab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U_α i n → v ∉ U_α i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    (hα_symm : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → α i n (v, u) = -α i n (u, v))
    {M : ℝ} (hM : 0 ≤ M) (hα_bound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    {C_gram : ℝ} (hC_gram : 0 ≤ C_gram)
    (hGram : ∀ᶠ n : ℕ in atTop,
      GramBounded (Matrix.of fun i j : Fin k ↦ finiteEdgeInner (G n) (α i n) (α j n)) C_gram)
    (ℬ : ∀ n, Set (V n × V n → ℝ))
    {M_seq K_seq : ℕ → ℝ} (hM_pos : ∀ n, 0 < M_seq n) (hM_tend : Tendsto M_seq atTop atTop)
    (hℬ_bound : ∀ n, ∀ β ∈ ℬ n, ∀ u v : V n, (G n).Adj u v → |β (u, v)| ≤ M_seq n)
    (hℬ_net : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ w : V n × V n → ℝ,
      (∀ u v : V n, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin k, finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v : V n, (G n).Adj u v → |w (u, v)| ≤ M_seq n) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < η)
    (U_bdry : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU_bdry : ∀ n, ((U_bdry n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hθM : Tendsto (fun n : ℕ ↦ θ n * (M_seq n) ^ 2) atTop (𝓝 0))
    (hext : ∀ n, ∀ β ∈ ℬ n, ∃ h_β : V (n + 1) → ℝ,
      (∀ u : V (n + 1), |h_β u| ≤ K_seq n * M_seq n) ∧
      (∀ u v : V (n + 1), (G (n + 1)).Adj u v → |h_β v - h_β u| ≤ M_seq n) ∧
      (∀ u v : V (n + 1), (G (n + 1)).Adj u v → u ∉ U_bdry n → v ∉ U_bdry n →
        h_β v - h_β u = β (f n u, f n v)))
    (α_lim : Fin k → Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (hα_lim : ∀ i : Fin k, (α_lim i : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure]
      stabilizedEdgeLimit f (α i))
    {γ : Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure}
    (hγ_mem : γ ∈
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace)
    (horth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure) _ γ (α_lim i) =
        0) : γ = 0 := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  obtain ⟨_, _, hγ_anti, _⟩ := 𝒢.mem_circulationSubspace_iff.mp hγ_mem
  exact eq_zero_of_isCirculation_aux hprop hd 𝒢.edgeMeasure
    (invLimGraphing_edgeMeasure_eq hprop hd hsumm_bij) α U_α hsumm_U_α hα_stab hα_symm hM
    hα_bound hC_gram hGram ℬ hM_pos hM_tend hℬ_bound hℬ_net U_bdry hU_bdry hθM hext α_lim
    hα_lim hγ_anti
    (fun h hh _ hC _ ↦ (𝒢.mem_circulationSubspace_iff_inner_eq_zero.mp hγ_mem).2 h hh hC) horth

/-- Span containment `𝒢.circulationSubspace ≤ Submodule.span ℝ (Set.range α_lim)`
(`Theorem thm:finitely_many_circ`). -/
theorem circulationSubspace_le_span {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    {k : ℕ} (α : Fin k → ∀ n, V n × V n → ℝ) (U_α : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U_α : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U_α i n)).toReal))
    (hα_stab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U_α i n → v ∉ U_α i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    (hα_circ : ∀ i : Fin k, ∀ n : ℕ, IsFiniteCirculation (G n) (α i n))
    {M : ℝ} (hM : 0 ≤ M) (hα_bound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    {C_gram : ℝ} (hC_gram : 0 ≤ C_gram)
    (hGram : ∀ᶠ n : ℕ in atTop,
      GramBounded (Matrix.of fun i j : Fin k ↦ finiteEdgeInner (G n) (α i n) (α j n)) C_gram)
    (ℬ : ∀ n, Set (V n × V n → ℝ))
    {M_seq K_seq : ℕ → ℝ} (hM_pos : ∀ n, 0 < M_seq n) (hM_tend : Tendsto M_seq atTop atTop)
    (hℬ_bound : ∀ n, ∀ β ∈ ℬ n, ∀ u v : V n, (G n).Adj u v → |β (u, v)| ≤ M_seq n)
    (hℬ_net : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ w : V n × V n → ℝ,
      (∀ u v : V n, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin k, finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v : V n, (G n).Adj u v → |w (u, v)| ≤ M_seq n) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < η)
    (U_bdry : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU_bdry : ∀ n, ((U_bdry n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hθM : Tendsto (fun n : ℕ ↦ θ n * (M_seq n) ^ 2) atTop (𝓝 0))
    (hext : ∀ n, ∀ β ∈ ℬ n, ∃ h_β : V (n + 1) → ℝ,
      (∀ u : V (n + 1), |h_β u| ≤ K_seq n * M_seq n) ∧
      (∀ u v : V (n + 1), (G (n + 1)).Adj u v → |h_β v - h_β u| ≤ M_seq n) ∧
      (∀ u v : V (n + 1), (G (n + 1)).Adj u v → u ∉ U_bdry n → v ∉ U_bdry n →
        h_β v - h_β u = β (f n u, f n v)))
    (α_lim : Fin k → Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (hα_lim : ∀ i : Fin k, (α_lim i : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure]
      stabilizedEdgeLimit f (α i)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace ≤
      Submodule.span ℝ (Set.range α_lim) := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  let S : Submodule ℝ (Lp ℝ 2 𝒢.edgeMeasure) := Submodule.span ℝ (Set.range α_lim)
  have hS_fd : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range α_lim)
  have hS_le : S ≤ 𝒢.circulationSubspace := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
    exact mem_circulationSubspace_of_ae_eq_stabilizedEdgeLimit hprop hd hsumm_bij (α i) (U_α i)
      (hsumm_U_α i) (hα_stab i) (hα_circ i) (hα_bound i) (α_lim i) (hα_lim i)
  intro γ hγ
  let P := S.orthogonalProjectionOnto
  have hrem_mem : γ - (P γ : Lp ℝ 2 𝒢.edgeMeasure) ∈ 𝒢.circulationSubspace :=
    𝒢.circulationSubspace.sub_mem hγ (hS_le (Submodule.coe_mem (P γ)))
  have hrem_orth : ∀ i : Fin k,
      @inner ℝ (Lp ℝ 2 𝒢.edgeMeasure) _ (γ - (P γ : Lp ℝ 2 𝒢.edgeMeasure)) (α_lim i) = 0 :=
    fun i ↦ by
      have hproj : @inner ℝ (Lp ℝ 2 𝒢.edgeMeasure) _ (P γ : Lp ℝ 2 𝒢.edgeMeasure) (α_lim i) =
          @inner ℝ (Lp ℝ 2 𝒢.edgeMeasure) _ γ (α_lim i) := by
        simpa only [P, Submodule.coe_inner] using
          S.inner_orthogonalProjectionOnto_eq_of_mem_right
            ⟨α_lim i, Submodule.subset_span ⟨i, rfl⟩⟩ γ
      rw [inner_sub_left, hproj, sub_self]
  have hrem_zero : γ - (P γ : Lp ℝ 2 𝒢.edgeMeasure) = 0 :=
    eq_zero_of_mem_circulationSubspace_of_inner_eq_zero hprop hd hsumm_bij α U_α hsumm_U_α
      hα_stab (fun i n ↦ (isFiniteCirculation_iff.mp (hα_circ i n)).1) hM hα_bound hC_gram hGram
      ℬ hM_pos hM_tend hℬ_bound hℬ_net U_bdry hU_bdry hθM hext α_lim hα_lim hrem_mem hrem_orth
  rw [sub_eq_zero.mp hrem_zero]; exact Submodule.coe_mem (P γ)

/-- Exact identification `𝒢.circulationSubspace = Submodule.span ℝ (Set.range α_lim)`
(`Theorem thm:finitely_many_circ`) from span containment and finite-level circulation membership. -/
theorem circulationSubspace_eq_span {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    {k : ℕ} (α : Fin k → ∀ n, V n × V n → ℝ) (U_α : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U_α : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U_α i n)).toReal))
    (hα_stab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U_α i n → v ∉ U_α i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    (hα_circ : ∀ i : Fin k, ∀ n : ℕ, IsFiniteCirculation (G n) (α i n))
    {M : ℝ} (hα_bound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    (α_lim : Fin k → Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (hα_lim : ∀ i : Fin k, (α_lim i : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure]
      stabilizedEdgeLimit f (α i))
    (hle : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace ≤
      Submodule.span ℝ (Set.range α_lim)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace =
      Submodule.span ℝ (Set.range α_lim) := by
  refine le_antisymm hle (Submodule.span_le.mpr ?_); rintro _ ⟨i, rfl⟩
  exact mem_circulationSubspace_of_ae_eq_stabilizedEdgeLimit hprop hd hsumm_bij (α i) (U_α i)
    (hsumm_U_α i) (hα_stab i) (hα_circ i) (hα_bound i) (α_lim i) (hα_lim i)

/-- Treeing corollary: when `𝒢.measure` is atomless and `𝒢.circulationSubspace` lies inside a
finite-dimensional span, `𝒢` is a treeing (`CycleObstruction`). -/
theorem isTreeing_of_circulationSubspace_le_span {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    [MeasureTheory.IsAtomless
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).measure]
    {k : ℕ} (α_lim : Fin k → Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (hle : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace ≤
      Submodule.span ℝ (Set.range α_lim)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).IsTreeing := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  have hS_fd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range α_lim)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range α_lim)
  exact 𝒢.isTreeing_of_finiteDimensional_circulationSubspace (Submodule.finiteDimensional_of_le hle)

/-- Dimension corollary: when `𝒢.circulationSubspace = Submodule.span ℝ (Set.range α_lim)` and
`α_lim` is linearly independent, `Module.finrank ℝ 𝒢.circulationSubspace = k`. -/
theorem finrank_circulationSubspace_eq {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    {k : ℕ} (α_lim : Fin k → Lp ℝ 2
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (heq : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace =
      Submodule.span ℝ (Set.range α_lim))
    (hli : LinearIndependent ℝ α_lim) :
    Module.finrank ℝ
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).circulationSubspace = k := by
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

end PotentialEstimates

end PotentialLiftAndElimination

end Papers.arxiv_2512_17071
