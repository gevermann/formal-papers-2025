module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05323.LiraSyntax
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic and Rational-Lattice Preliminaries for LIRA/LRA Ramsey Elimination

This module establishes the subsequence thinning, rational subspace projection/section,
discrete-lattice limit decomposition, and backward clique-construction lemmas used by both
`LiraElimination` and `ExLraElimination`.

## Main results

* `Papers.arxiv_2511_05323.exists_strictMono_forall_tendsto`: Simultaneous subsequence thinning
  for upper-bounded real sequences into `-∞` or finite real limits.
* `Papers.arxiv_2511_05323.exists_strictMono_const_mod`: Simultaneous residue stabilization
  modulo a positive integer modulus `M : ℕ+` via `Cslib.infinite_pigeonhole_principle`.
* `Papers.arxiv_2511_05323.exists_strictMono_lt_or_eq_zero`: Simultaneous sign stabilization for
  nonpositive real sequences.
* `Papers.arxiv_2511_05323.lira_limit_decomp`: Discrete-lattice decomposition of converging
  mixed integer-real rational linear images into exact mixed limit, kernel part, and vanishing real
  remainder.
* `Papers.arxiv_2511_05323.lira_cube_backward`: Backward cube construction turning a 5-tuple
  witness `(uZ, wInfZ, uR, wInfR, w0)` into an infinite directed clique in `ℤ^{k₁} × ℝ^{k₂}`.
-/

public section

namespace Papers.arxiv_2511_05323

open Filter Topology
open scoped Matrix

/-! ### Subsequence Thinning Primitives -/

private noncomputable def buildAtBotSeq (f : ℕ → ℝ)
    (hunb : ∀ N : ℕ, ∀ C : ℝ, ∃ m > N, f m < C) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Classical.choose (hunb (buildAtBotSeq f hunb n) (-(n + 1 : ℝ)))

/-- Every real sequence bounded above has a strictly increasing subsequence that either diverges
to `-∞` (`atBot`) or converges to a finite real limit. -/
theorem exists_strictMono_tendsto_atBot_or_nhds (f : ℕ → ℝ) (hB : ∃ B : ℝ, ∀ n, f n ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (Tendsto (f ∘ σ) atTop atBot ∨ ∃ γ : ℝ, Tendsto (f ∘ σ) atTop (𝓝 γ)) := by
  classical
  obtain ⟨B, hB⟩ := hB
  by_cases hA : ∃ A : ℝ, ∀ n, A ≤ f n
  · obtain ⟨A, hA⟩ := hA
    obtain ⟨γ, _, σ, hσ, hlim⟩ :=
      isCompact_Icc.tendsto_subseq (x := f) (fun n => ⟨hA n, hB n⟩)
    exact ⟨σ, hσ, Or.inr ⟨γ, hlim⟩⟩
  · have hunb : ∀ N : ℕ, ∀ C : ℝ, ∃ m > N, f m < C := by
      intro N C
      by_contra h
      push Not at h
      let S : Finset ℕ := Finset.range (N + 1)
      have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      let A : ℝ := min C (S.inf' hS f)
      refine hA ⟨A, fun n => ?_⟩
      by_cases hn : n ≤ N
      · exact le_trans (min_le_right _ _)
          (Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      · exact le_trans (min_le_left _ _) (h n (Nat.lt_of_not_ge hn))
    let build := buildAtBotSeq f hunb
    have hstep : ∀ n, build n < build (n + 1) ∧ f (build (n + 1)) < -(n + 1 : ℝ) := fun n =>
      Classical.choose_spec (hunb (build n) (-(n + 1 : ℝ)))
    have hσ : StrictMono build := strictMono_nat_of_lt_succ fun n => (hstep n).1
    refine ⟨build, hσ, Or.inl ?_⟩
    rw [tendsto_atBot]
    intro C
    obtain ⟨K, hK⟩ := exists_nat_gt (-C)
    rw [eventually_atTop]
    refine ⟨K + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : f (build (m + 1)) < -(m + 1 : ℝ) := (hstep m).2
    have h2 : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show K ≤ m by omega)
    dsimp only [Function.comp_apply]
    linarith

/-- Simultaneously thin a finite list of upper-bounded real sequences so each either diverges to
`-∞` or converges to a real limit. -/
theorem exists_strictMono_forall_tendsto (L : List (ℕ → ℝ))
    (hB : ∀ f ∈ L, ∃ B : ℝ, ∀ n, f n ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ f ∈ L, Tendsto (f ∘ σ) atTop atBot ∨ ∃ γ : ℝ, Tendsto (f ∘ σ) atTop (𝓝 γ) := by
  induction L with
  | nil => exact ⟨id, strictMono_id, fun _ h => by simp at h⟩
  | cons f rest ih =>
    obtain ⟨σ₁, hσ₁, hrest⟩ := ih (fun g hg => hB g (by simp [hg]))
    obtain ⟨B, hBf⟩ := hB f (by simp)
    obtain ⟨σ₂, hσ₂, hf⟩ :=
      exists_strictMono_tendsto_atBot_or_nhds (f ∘ σ₁) ⟨B, fun n => hBf (σ₁ n)⟩
    refine ⟨σ₁ ∘ σ₂, hσ₁.comp hσ₂, fun g hg => ?_⟩
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simpa [Function.comp_assoc] using hf
    · rcases hrest g hg with hbot | ⟨γ, hγ⟩
      · exact Or.inl (hbot.comp hσ₂.tendsto_atTop)
      · exact Or.inr ⟨γ, hγ.comp hσ₂.tendsto_atTop⟩

/-- Pass to a strictly increasing subsequence along which every integer coordinate has constant
residue modulo `M : ℕ+`. -/
theorem exists_strictMono_const_mod {k₁ : ℕ} (vZ : ℕ → Fin k₁ → ℤ) (M : ℕ+) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ n, ∀ i : Fin k₁, (M : ℤ) ∣ (vZ (σ n) i - vZ (σ 0) i) := by
  classical
  have : NeZero M.1 := ⟨M.2.ne'⟩
  let f : ℕ → (Fin k₁ → ZMod M.1) := fun n i => (vZ n i : ZMod M.1)
  obtain ⟨r, s, hs_inf, -, hconst⟩ :=
    Cslib.infinite_pigeonhole_principle f (s := Set.univ) Set.infinite_univ
  refine ⟨Nat.nth (· ∈ s), Nat.nth_strictMono hs_inf, fun n i => ?_⟩
  have h0 : f (Nat.nth (· ∈ s) 0) = r := hconst _ (Nat.nth_mem_of_infinite hs_inf 0)
  have hn : f (Nat.nth (· ∈ s) n) = r := hconst _ (Nat.nth_mem_of_infinite hs_inf n)
  have heq : (vZ (Nat.nth (· ∈ s) 0) i : ZMod M.1) = (vZ (Nat.nth (· ∈ s) n) i : ZMod M.1) := by
    simpa [f] using congr_fun (h0.trans hn.symm) i
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M.1).mp heq

/-- Thin a finite list of nonpositive real sequences so each is either identically `0` or strictly
negative everywhere along the subsequence. -/
theorem exists_strictMono_lt_or_eq_zero (L : List (ℕ → ℝ))
    (hle : ∀ f ∈ L, ∀ n, f n ≤ 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ f ∈ L, (∀ n, f (σ n) = 0) ∨ (∀ n, f (σ n) < 0) := by
  classical
  induction L with
  | nil => exact ⟨id, strictMono_id, fun _ h => by simp at h⟩
  | cons f rest ih =>
    obtain ⟨σ₁, hσ₁, hrest⟩ := ih (fun g hg => hle g (by simp [hg]))
    let Z : Set ℕ := {n | f (σ₁ n) = 0}
    by_cases hZ : Z.Infinite
    · let σ₂ := Nat.nth (· ∈ Z)
      have hσ₂ : StrictMono σ₂ := Nat.nth_strictMono hZ
      refine ⟨σ₁ ∘ σ₂, hσ₁.comp hσ₂, fun g hg => ?_⟩
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Or.inl fun n => Nat.nth_mem_of_infinite hZ n
      · rcases hrest g hg with hz | hlt
        · exact Or.inl fun n => hz (σ₂ n)
        · exact Or.inr fun n => hlt (σ₂ n)
    · have hfin : Z.Finite := Set.not_infinite.mp hZ
      obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, f (σ₁ n) ≠ 0 := by
        by_cases hne : hfin.toFinset.Nonempty
        · refine ⟨hfin.toFinset.max' hne + 1, fun n hn h0 => ?_⟩
          have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr h0
          have hle' := Finset.le_max' hfin.toFinset n hmem
          omega
        · refine ⟨0, fun n _ h0 => hne ⟨n, hfin.mem_toFinset.mpr h0⟩⟩
      let σ₂ : ℕ → ℕ := fun n => n + N
      have hσ₂ : StrictMono σ₂ := fun a b hab => by simp [σ₂]; omega
      refine ⟨σ₁ ∘ σ₂, hσ₁.comp hσ₂, fun g hg => ?_⟩
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · refine Or.inr fun n => lt_of_le_of_ne (hle g (by simp) _) (hN (n + N) (by omega))
      · rcases hrest g hg with hz | hlt
        · exact Or.inl fun n => hz (σ₂ n)
        · exact Or.inr fun n => hlt (σ₂ n)

/-! ### Rational Matrix Decomposition & Discrete-Lattice Limit Theorem -/

/-- For any field `K` and matrix `M : Matrix (Fin m) (Fin k₂) K`, there exist matrices
`P : Matrix (Fin m) (Fin m) K` and `S : Matrix (Fin k₂) (Fin m) K` satisfying
`P * M = 0` and `M * S + P = 1`. -/
theorem exists_field_proj_section {K : Type*} [Field K] {m k₂ : ℕ} (M : Matrix (Fin m) (Fin k₂) K) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (S : Matrix (Fin k₂) (Fin m) K),
      P * M = 0 ∧ M * S + P = 1 := by
  classical
  let T : (Fin k₂ → K) →ₗ[K] (Fin m → K) := Matrix.toLin' M
  let U : Submodule K (Fin m → K) := LinearMap.range T
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  let projU : (Fin m → K) →ₗ[K] U := U.projectionOnto V hUV
  let projV : (Fin m → K) →ₗ[K] V := V.projectionOnto U hUV.symm
  let πV : (Fin m → K) →ₗ[K] (Fin m → K) := V.subtype.comp projV
  let Kker : Submodule K (Fin k₂ → K) := LinearMap.ker T
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl Kker
  let T_W : W →ₗ[K] U := (LinearMap.rangeRestrict T).comp W.subtype
  have hT_W_inj : Function.Injective T_W := by
    intro x y hxy
    have h0 : T ((x : Fin k₂ → K) - (y : Fin k₂ → K)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congr_arg Subtype.val hxy
    have hmemK : (x : Fin k₂ → K) - (y : Fin k₂ → K) ∈ Kker := h0
    have hmemW : (x : Fin k₂ → K) - (y : Fin k₂ → K) ∈ W := W.sub_mem x.2 y.2
    have hzero : (x : Fin k₂ → K) - (y : Fin k₂ → K) = 0 :=
      Submodule.disjoint_def.mp hKW.disjoint _ hmemK hmemW
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hT_W_surj : Function.Surjective T_W := by
    rintro ⟨y, x, rfl⟩
    let xK : Kker := Kker.projectionOnto W hKW x
    let xW : W := W.projectionOnto Kker hKW.symm x
    have hx : (xK : Fin k₂ → K) + (xW : Fin k₂ → K) = x := by
      simpa only [xK, xW, Submodule.coe_projectionOnto_apply] using
        Submodule.projection_add_projection_eq_self hKW x
    refine ⟨xW, Subtype.ext ?_⟩
    change T (xW : Fin k₂ → K) = T x
    have hK0 : T (xK : Fin k₂ → K) = 0 := xK.2
    calc
      T (xW : Fin k₂ → K) = T (xK : Fin k₂ → K) + T (xW : Fin k₂ → K) := by rw [hK0, zero_add]
      _ = T ((xK : Fin k₂ → K) + (xW : Fin k₂ → K)) := (map_add T _ _).symm
      _ = T x := by rw [hx]
  let eW : W ≃ₗ[K] U := LinearEquiv.ofBijective T_W ⟨hT_W_inj, hT_W_surj⟩
  let Slin : (Fin m → K) →ₗ[K] (Fin k₂ → K) := W.subtype.comp (eW.symm.toLinearMap.comp projU)
  let P : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix' πV
  let S : Matrix (Fin k₂) (Fin m) K := LinearMap.toMatrix' Slin
  refine ⟨P, S, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_mul, map_zero, LinearMap.comp_apply, LinearMap.zero_apply]
    have hP : Matrix.toLin' P = πV := Matrix.toLin'_toMatrix' πV
    rw [hP]
    change (V.subtype (projV (T x))) = 0
    have hmem : T x ∈ U := LinearMap.mem_range_self T x
    have h0 : projV (T x) = 0 :=
      Submodule.projectionOnto_apply_right hUV.symm ⟨T x, hmem⟩
    simp [h0]
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    rw [map_add, Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    have hP : Matrix.toLin' P = πV := Matrix.toLin'_toMatrix' πV
    have hS : Matrix.toLin' S = Slin := Matrix.toLin'_toMatrix' Slin
    rw [hP, hS]
    have hTS : T (Slin y) = (projU y : Fin m → K) := by
      have h1 : T_W (eW.symm (projU y)) = projU y := eW.apply_symm_apply (projU y)
      exact congr_arg Subtype.val h1
    have hsum : (projU y : Fin m → K) + (projV y : Fin m → K) = y := by
      simpa only [projU, projV, Submodule.coe_projectionOnto_apply] using
        Submodule.projection_add_projection_eq_self hUV y
    change T (Slin y) + (projV y : Fin m → K) = y
    rw [hTS, hsum]

/-- A convergent sequence of integer casts in `ℝ` is eventually constant. -/
theorem intCast_tendsto_eventually_const {z : ℕ → ℤ} {L : ℝ}
    (hlim : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ n ≥ N, z n = z N ∧ (z N : ℝ) = L := by
  have h1 := Metric.tendsto_atTop.mp hlim (1 / 2) (by positivity)
  obtain ⟨N, hN⟩ := h1
  have hdN : |(z N : ℝ) - L| < 1 / 2 := by simpa [Real.dist_eq] using hN N le_rfl
  have hEqOf : ∀ n ≥ N, z n = z N := by
    intro n hn
    have hdn : |(z n : ℝ) - L| < 1 / 2 := by simpa [Real.dist_eq] using hN n hn
    have hdiff : |(z n : ℝ) - (z N : ℝ)| < 1 := by
      calc
        |(z n : ℝ) - (z N : ℝ)| = |((z n : ℝ) - L) - ((z N : ℝ) - L)| := by ring_nf
        _ ≤ |(z n : ℝ) - L| + |(z N : ℝ) - L| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hdn hdN
        _ = 1 := by norm_num
    have hlt : |(z n - z N : ℤ)| < 1 := by exact_mod_cast hdiff
    have habs := abs_lt.mp hlt
    omega
  have hlimEq : (z N : ℝ) = L := by
    have hconst : Tendsto (fun k => (z (k + N) : ℝ)) atTop (𝓝 (z N : ℝ)) := by
      have hfn : (fun k => (z (k + N) : ℝ)) = fun _ => (z N : ℝ) := by
        funext k
        rw [hEqOf (k + N) (by omega)]
      rw [hfn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst (hlim.comp (tendsto_add_atTop_nat N))
  exact ⟨N, fun n hn => ⟨hEqOf n hn, hlimEq⟩⟩

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Discrete-lattice limit decomposition for mixed LIRA**:
Given rational matrices `MZ`, `MR` and a sequence `(vZ n, vR n) ∈ ℤ^{k₁} × ℝ^{k₂}` whose combined
linear image `MZ *ᵥ vZ n + MR *ᵥ vR n` converges to `γ ∈ ℝ^m`, there is a tail index `N₀`, an
exact mixed-domain limit point `(vZ N₀, uR) ∈ ℤ^{k₁} × ℝ^{k₂}`, kernel parts
`(vZ (n + N₀) - vZ N₀, pR n)`, and vanishing real remainders `qR n → 0`. -/
theorem lira_limit_decomp {m k₁ k₂ : ℕ}
    (MZ : Matrix (Fin m) (Fin k₁) ℚ) (MR : Matrix (Fin m) (Fin k₂) ℚ)
    (vZ : ℕ → Fin k₁ → ℤ) (vR : ℕ → Fin k₂ → ℝ) (γ : Fin m → ℝ)
    (hlim : ∀ r : Fin m, Tendsto
      (fun n => (∑ i, (MZ r i : ℝ) * (vZ n i : ℝ)) + (∑ j, (MR r j : ℝ) * vR n j))
      atTop (𝓝 (γ r))) :
    ∃ (N₀ : ℕ) (uR : Fin k₂ → ℝ) (pR qR : ℕ → Fin k₂ → ℝ),
      (∀ r : Fin m, (∑ i, (MZ r i : ℝ) * (vZ N₀ i : ℝ)) + (∑ j, (MR r j : ℝ) * uR j) = γ r) ∧
      (∀ n, ∀ j : Fin k₂, vR (n + N₀) j = uR j + pR n j + qR n j) ∧
      (∀ n, ∀ r : Fin m,
        (∑ i, (MZ r i : ℝ) * ((vZ (n + N₀) i - vZ N₀ i : ℤ) : ℝ)) +
          (∑ j, (MR r j : ℝ) * pR n j) = 0) ∧
      (∀ j : Fin k₂, Tendsto (fun n => qR n j) atTop (𝓝 0)) := by
  classical
  obtain ⟨P, S, hPM, hMSP⟩ := exists_field_proj_section MR
  let castHom : ℚ →+* ℝ := Rat.castHom ℝ
  let PR : Matrix (Fin m) (Fin m) ℝ := P.map castHom
  let SR : Matrix (Fin k₂) (Fin m) ℝ := S.map castHom
  let MZR : Matrix (Fin m) (Fin k₁) ℝ := MZ.map castHom
  let MRR : Matrix (Fin m) (Fin k₂) ℝ := MR.map castHom
  have hPMR : PR * MRR = 0 := by
    have := congr_arg (Matrix.map · castHom) hPM
    simpa [PR, MRR, Matrix.map_mul, Matrix.map_zero] using this
  have hMSPR : MRR * SR + PR = 1 := by
    have := congr_arg (Matrix.map · castHom) hMSP
    simpa [PR, SR, MRR, Matrix.map_add, Matrix.map_mul, Matrix.map_one] using this
  let PMZ : Matrix (Fin m) (Fin k₁) ℚ := P * MZ
  let PMZR : Matrix (Fin m) (Fin k₁) ℝ := PMZ.map castHom
  have hPMZ_eq : PR * MZR = PMZR := by
    simp [PR, MZR, PMZR, PMZ, Matrix.map_mul]
  let D : ℕ := ∏ r : Fin m, ∏ i : Fin k₁, (PMZ r i).den
  have hDpos : 0 < D :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => (PMZ r i).den_nz)
  have hDint : ∀ r i, ∃ c : ℤ, (D : ℝ) * (PMZ r i : ℝ) = (c : ℝ) := by
    intro r i
    have hdvd1 : (PMZ r i).den ∣ ∏ j : Fin k₁, (PMZ r j).den :=
      Finset.dvd_prod_of_mem (fun j : Fin k₁ => (PMZ r j).den) (Finset.mem_univ i)
    have hdvd2 : (∏ j : Fin k₁, (PMZ r j).den) ∣ D :=
      Finset.dvd_prod_of_mem (fun s : Fin m => ∏ j : Fin k₁, (PMZ s j).den) (Finset.mem_univ r)
    obtain ⟨q, hq⟩ := dvd_trans hdvd1 hdvd2
    refine ⟨(PMZ r i).num * (q : ℤ), ?_⟩
    have hden0 : ((PMZ r i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (PMZ r i).den_nz
    have hqR : (D : ℝ) = ((PMZ r i).den : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [hqR, Rat.cast_def]
    push_cast
    field_simp [hden0]
  let C : Fin m → Fin k₁ → ℤ := fun r i => Classical.choose (hDint r i)
  have hC : ∀ r i, (D : ℝ) * (PMZ r i : ℝ) = (C r i : ℝ) := fun r i =>
    Classical.choose_spec (hDint r i)
  let Tvec : ℕ → Fin m → ℝ := fun n r =>
    (∑ i, (MZ r i : ℝ) * (vZ n i : ℝ)) + (∑ j, (MR r j : ℝ) * vR n j)
  have hPT : ∀ n r, (PR *ᵥ Tvec n) r = (PMZR *ᵥ (fun i => (vZ n i : ℝ))) r := by
    intro n r
    have hsplit : Tvec n = MZR *ᵥ (fun i => (vZ n i : ℝ)) + MRR *ᵥ vR n := by
      funext s
      simp [Tvec, Matrix.mulVec, dotProduct, MZR, MRR, castHom]
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hPMR, Matrix.zero_mulVec, add_zero, hPMZ_eq]
  have hconst_r : ∀ r : Fin m, ∃ Nr : ℕ, ∀ n ≥ Nr,
      (PMZR *ᵥ (fun i => (vZ n i : ℝ))) r = (PR *ᵥ γ) r := by
    intro r
    have hTlim : Tendsto (fun n => (PR *ᵥ Tvec n) r) atTop (𝓝 ((PR *ᵥ γ) r)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finset_sum_real _ (fun s n => PR r s * Tvec n s) (fun s => PR r s * γ s)
        fun s _ => (hlim s).const_mul (PR r s)
    have hDlim : Tendsto (fun n => (D : ℝ) * (PMZR *ᵥ (fun i => (vZ n i : ℝ))) r)
        atTop (𝓝 ((D : ℝ) * (PR *ᵥ γ) r)) := by
      have h1 := hTlim.const_mul (D : ℝ)
      simpa only [hPT] using h1
    have hZcast : ∀ n, (D : ℝ) * (PMZR *ᵥ (fun i => (vZ n i : ℝ))) r =
        ((∑ i, C r i * vZ n i : ℤ) : ℝ) := by
      intro n
      simp only [Matrix.mulVec, dotProduct, PMZR, Matrix.map_apply, castHom, Rat.coe_castHom,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, hC r i]
    have hZlim : Tendsto (fun n => ((∑ i, C r i * vZ n i : ℤ) : ℝ))
        atTop (𝓝 ((D : ℝ) * (PR *ᵥ γ) r)) := by
      simpa only [hZcast] using hDlim
    obtain ⟨Nr, hNr⟩ := intCast_tendsto_eventually_const hZlim
    refine ⟨Nr, fun n hn => ?_⟩
    have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have hEq := (hNr n hn).1
    have hL := (hNr n hn).2
    have hmul : (D : ℝ) * (PMZR *ᵥ (fun i => (vZ n i : ℝ))) r = (D : ℝ) * (PR *ᵥ γ) r := by
      rw [hZcast n, hEq, hL]
    exact mul_left_cancel₀ hDR hmul
  let N₀ : ℕ := Finset.univ.sup (fun r : Fin m => Classical.choose (hconst_r r))
  have hPeq : ∀ n ≥ N₀, PR *ᵥ (MZR *ᵥ (fun i => (vZ n i : ℝ))) = PR *ᵥ γ := by
    intro n hn
    funext r
    have hge : Classical.choose (hconst_r r) ≤ N₀ :=
      Finset.le_sup (f := fun r : Fin m => Classical.choose (hconst_r r)) (Finset.mem_univ r)
    rw [Matrix.mulVec_mulVec, hPMZ_eq]
    exact Classical.choose_spec (hconst_r r) n (le_trans hge hn)
  let uZ_R : Fin k₁ → ℝ := fun i => (vZ N₀ i : ℝ)
  let uR : Fin k₂ → ℝ := SR *ᵥ (γ - MZR *ᵥ uZ_R)
  let qR : ℕ → Fin k₂ → ℝ := fun n => SR *ᵥ (Tvec (n + N₀) - γ)
  let pR : ℕ → Fin k₂ → ℝ := fun n => (vR (n + N₀) - uR) - qR n
  have hMR_SR : ∀ w : Fin m → ℝ, MRR *ᵥ (SR *ᵥ w) = w - PR *ᵥ w := by
    intro w
    have h1 : MRR *ᵥ (SR *ᵥ w) + PR *ᵥ w = w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hMSPR, Matrix.one_mulVec]
    funext r
    have hr := congr_fun h1 r
    simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢
    linarith
  refine ⟨N₀, uR, pR, qR, ?_, ?_, ?_, ?_⟩
  · intro r
    have hvec : MZR *ᵥ uZ_R + MRR *ᵥ uR = γ := by
      dsimp only [uR]
      rw [hMR_SR, Matrix.mulVec_sub, hPeq N₀ le_rfl]
      funext s
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    simpa [MZR, MRR, uZ_R, Matrix.mulVec, dotProduct, castHom] using congr_fun hvec r
  · intro n j
    simp only [pR, Pi.sub_apply]
    ring
  · intro n r
    have hu : MZR *ᵥ uZ_R + MRR *ᵥ uR = γ := by
      dsimp only [uR]
      rw [hMR_SR, Matrix.mulVec_sub, hPeq N₀ le_rfl]
      funext s
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hTsplit : Tvec (n + N₀) =
        MZR *ᵥ (fun i => (vZ (n + N₀) i : ℝ)) + MRR *ᵥ vR (n + N₀) := by
      funext s
      simp [Tvec, Matrix.mulVec, dotProduct, MZR, MRR, castHom]
    have hdiff : MZR *ᵥ (fun i => ((vZ (n + N₀) i - vZ N₀ i : ℤ) : ℝ)) +
        MRR *ᵥ (vR (n + N₀) - uR) = Tvec (n + N₀) - γ := by
      have hsubZ : (fun i => ((vZ (n + N₀) i - vZ N₀ i : ℤ) : ℝ)) =
          (fun i => (vZ (n + N₀) i : ℝ)) - uZ_R := by
        funext i
        simp [uZ_R]
      rw [hsubZ, Matrix.mulVec_sub, Matrix.mulVec_sub, hTsplit, ← hu]
      funext s
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hker : MZR *ᵥ (fun i => ((vZ (n + N₀) i - vZ N₀ i : ℤ) : ℝ)) + MRR *ᵥ pR n = 0 := by
      dsimp only [pR]
      rw [Matrix.mulVec_sub, ← add_sub_assoc, hdiff]
      dsimp only [qR]
      rw [hMR_SR]
      have hPq : PR *ᵥ (Tvec (n + N₀) - γ) = 0 := by
        rw [Matrix.mulVec_sub, hTsplit, Matrix.mulVec_add,
          Matrix.mulVec_mulVec (vR (n + N₀)) PR MRR, hPMR, Matrix.zero_mulVec, add_zero,
          hPeq (n + N₀) (by omega), sub_self]
      rw [hPq, sub_zero, sub_self]
    simpa [MZR, MRR, Matrix.mulVec, dotProduct, castHom] using congr_fun hker r
  · intro j
    have h0 : Tendsto (fun n => (SR *ᵥ (Tvec (n + N₀) - γ)) j) atTop (𝓝 ((SR *ᵥ 0) j)) := by
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      have hsum : Tendsto (fun n => ∑ r : Fin m, SR j r * (Tvec (n + N₀) r - γ r))
          atTop (𝓝 (∑ r : Fin m, SR j r * (γ r - γ r))) :=
        tendsto_finset_sum_real _ (fun r n => SR j r * (Tvec (n + N₀) r - γ r))
          (fun r => SR j r * (γ r - γ r)) fun r _ => by
            have hr : Tendsto (fun n => Tvec (n + N₀) r) atTop (𝓝 (γ r)) :=
              (hlim r).comp (tendsto_add_atTop_nat N₀)
            exact (hr.sub tendsto_const_nhds).const_mul (SR j r)
      simpa only [Pi.sub_apply, sub_self, mul_zero, Finset.sum_const_zero] using hsum
    simpa [qR, Matrix.mulVec_zero] using h0

/-! ### Backward Cube Construction for Mixed LIRA -/

/-- Algebraic expansion of `f.evalDiff` on `(uZ + λᵢ wInfZ, uR + λᵢ wInfR + εᵢ w0)` and
`(uZ + λⱼ wInfZ, uR + λⱼ wInfR + εⱼ w0)`. -/
theorem evalDiff_ansatz {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ))
    (li lj : ℕ) (ei ej : ℝ) :
    f.evalDiff
      (fun i => uZ i + (li : ℤ) * wInfZ i, fun j => uR j + (li : ℝ) * wInfR j + ei * w0 j)
      (fun i => uZ i + (lj : ℤ) * wInfZ i, fun j => uR j + (lj : ℝ) * wInfR j + ej * w0 j) z =
      (lj : ℝ) * ((∑ i, (f.bZ i : ℝ) * (wInfZ i : ℝ)) + (∑ j, (f.bR j : ℝ) * wInfR j)) +
      (li : ℝ) * ((∑ i, (f.aZ i : ℝ) * (wInfZ i : ℝ)) + (∑ j, (f.aR j : ℝ) * wInfR j)) +
      f.evalDiff (uZ, uR) (uZ, uR) z +
      ei * (∑ j, (f.aR j : ℝ) * w0 j) +
      ej * (∑ j, (f.bR j : ℝ) * w0 j) := by
  simp only [LiraLinForm.evalDiff_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ (c : Fin k₁ → ℚ) (s : ℝ),
      ∑ i, (c i : ℝ) * (s * (wInfZ i : ℝ)) = ∑ i, s * ((c i : ℝ) * (wInfZ i : ℝ)) :=
    fun c s => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ (c : Fin k₂ → ℚ) (s : ℝ) (w : Fin k₂ → ℝ),
      ∑ j, (c j : ℝ) * (s * w j) = ∑ j, s * ((c j : ℝ) * w j) :=
    fun c s w => Finset.sum_congr rfl fun j _ => by ring
  rw [h1 f.aZ, h1 f.bZ, h2 f.aR _ wInfR, h2 f.aR _ w0, h2 f.bR _ wInfR, h2 f.bR _ w0]
  ring

private def iterNat (init : ℕ) (step : ℕ → ℕ) : ℕ → ℕ
  | 0 => init
  | n + 1 => step (iterNat init step n)

/-- **Backward Cube Theorem for Mixed LIRA**:
Given a finite list of `LiraAtom`s and a witness `(uZ, wInfZ, uR, wInfR, w0)` with a nonzero
direction, `M ∣ wInfZ`, and every atom's eliminated condition satisfied, there exists an infinite
directed clique in `ℤ^{k₁} × ℝ^{k₂}` simultaneously satisfying all atoms in the list. -/
theorem lira_cube_backward {k₁ k₂ p₁ p₂ : ℕ}
    (S : List (LiraAtom k₁ k₂ p₁ p₂)) (M : ℕ+)
    (hMod : ∀ a ∈ S, a.modulus.1 ∣ M.1)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ))
    (hdir : wInfZ ≠ 0 ∨ wInfR ≠ 0 ∨ w0 ≠ 0)
    (hdiv : ∀ i : Fin k₁, (M : ℤ) ∣ wInfZ i)
    (helim : ∀ a ∈ S, a.elim.eval
      (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2)) :
    RamseyExists (fun x y => ∀ a ∈ S, a.eval x y z) := by
  classical
  let t1 : LiraLinForm k₁ k₂ p₁ p₂ → ℝ := fun f =>
    (∑ i, (f.bZ i : ℝ) * (wInfZ i : ℝ)) + (∑ j, (f.bR j : ℝ) * wInfR j)
  let t2 : LiraLinForm k₁ k₂ p₁ p₂ → ℝ := fun f =>
    (∑ i, (f.aZ i : ℝ) * (wInfZ i : ℝ)) + (∑ j, (f.aR j : ℝ) * wInfR j)
  let t3 : LiraLinForm k₁ k₂ p₁ p₂ → ℝ := fun f => f.evalDiff (uZ, uR) (uZ, uR) z
  let t4 : LiraLinForm k₁ k₂ p₁ p₂ → ℝ := fun f => ∑ j, (f.aR j : ℝ) * w0 j
  let t5 : LiraLinForm k₁ k₂ p₁ p₂ → ℝ := fun f => ∑ j, (f.bR j : ℝ) * w0 j
  let linForms : List (LiraLinForm k₁ k₂ p₁ p₂) := S.filterMap fun a =>
    match a with | .lt f => some f | .le f => some f | .eq f => some f | _ => none
  let sumRho : ℝ := (linForms.map fun f =>
    if t4 f < 0 then (|t5 f| + 1) / (-t4 f) else 0).sum
  have hsumRho_nonneg : 0 ≤ sumRho := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨f, _, rfl⟩
    split_ifs with h
    · have hpos : 0 < -t4 f := by linarith
      positivity
    · exact le_rfl
  let denomRho : ℝ := 2 + sumRho
  have hdenomRho_pos : 0 < denomRho := by dsimp only [denomRho]; linarith
  let ρ : ℝ := 1 / denomRho
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_one : ρ < 1 := by
    rw [div_lt_one hdenomRho_pos]
    dsimp only [denomRho]
    linarith
  have hρ_bound : ∀ f ∈ linForms, t4 f < 0 → ρ * |t5 f| < -t4 f := by
    intro f hf ht4
    have hpos : 0 < -t4 f := by linarith
    have hmem : (|t5 f| + 1) / (-t4 f) ∈
        linForms.map (fun f => if t4 f < 0 then (|t5 f| + 1) / (-t4 f) else 0) :=
      List.mem_map.mpr ⟨f, hf, by simp [ht4]⟩
    have hle : (|t5 f| + 1) / (-t4 f) ≤ sumRho :=
      List.single_le_sum (fun x hx => by
        simp only [List.mem_map] at hx
        rcases hx with ⟨g, _, rfl⟩
        split_ifs with hg
        · have : 0 < -t4 g := by linarith
          positivity
        · exact le_rfl) _ hmem
    have hden : (|t5 f| + 1) / (-t4 f) < denomRho := by dsimp only [denomRho]; linarith
    have hmul : |t5 f| + 1 < denomRho * (-t4 f) := (div_lt_iff₀ hpos).mp hden
    dsimp only [ρ]
    rw [one_div, inv_mul_lt_iff₀ hdenomRho_pos]
    linarith
  let sumEps : ℝ := (linForms.map fun f =>
    if t3 f < 0 then (|t4 f| + |t5 f| + 1) / (-t3 f) else 0).sum
  have hsumEps_nonneg : 0 ≤ sumEps := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨f, _, rfl⟩
    split_ifs with h
    · have hpos : 0 < -t3 f := by linarith
      positivity
    · exact le_rfl
  let denomEps : ℝ := 2 + sumEps
  have hdenomEps_pos : 0 < denomEps := by dsimp only [denomEps]; linarith
  let ε₀ : ℝ := 1 / denomEps
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le_one : ε₀ ≤ 1 := by
    rw [div_le_one hdenomEps_pos]
    dsimp only [denomEps]
    linarith
  have hε₀_bound : ∀ f ∈ linForms, t3 f < 0 → ε₀ * (|t4 f| + |t5 f|) < -t3 f := by
    intro f hf ht3
    have hpos : 0 < -t3 f := by linarith
    have hmem : (|t4 f| + |t5 f| + 1) / (-t3 f) ∈
        linForms.map (fun f => if t3 f < 0 then (|t4 f| + |t5 f| + 1) / (-t3 f) else 0) :=
      List.mem_map.mpr ⟨f, hf, by simp [ht3]⟩
    have hle : (|t4 f| + |t5 f| + 1) / (-t3 f) ≤ sumEps :=
      List.single_le_sum (fun x hx => by
        simp only [List.mem_map] at hx
        rcases hx with ⟨g, _, rfl⟩
        split_ifs with hg
        · have : 0 < -t3 g := by linarith
          positivity
        · exact le_rfl) _ hmem
    have hden : (|t4 f| + |t5 f| + 1) / (-t3 f) < denomEps := by dsimp only [denomEps]; linarith
    have hmul : |t4 f| + |t5 f| + 1 < denomEps * (-t3 f) := (div_lt_iff₀ hpos).mp hden
    dsimp only [ε₀]
    rw [one_div, inv_mul_lt_iff₀ hdenomEps_pos]
    linarith
  let eps : ℕ → ℝ := fun n => ε₀ * ρ ^ n
  have heps_pos : ∀ n, 0 < eps n := fun n => by positivity
  have heps_le : ∀ n, eps n ≤ ε₀ := fun n => by
    have hpow : ρ ^ n ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
    simpa [eps] using mul_le_mul_of_nonneg_left hpow hε₀_pos.le
  have heps_strictAnti : StrictAnti eps := fun i j hij =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hρ_pos hρ_lt_one hij) hε₀_pos
  let lam0 : ℕ := 1 + (linForms.map fun f =>
    if t2 f < 0 then Nat.ceil ((|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f)) else 0).sum
  have hlam0_bound : ∀ f ∈ linForms, t2 f < 0 →
      |t3 f| + |t4 f| + |t5 f| < (lam0 : ℝ) * (-t2 f) := by
    intro f hf ht2
    have hpos : 0 < -t2 f := by linarith
    have hmem : Nat.ceil ((|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f)) ∈
        linForms.map (fun f =>
          if t2 f < 0 then Nat.ceil ((|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f)) else 0) :=
      List.mem_map.mpr ⟨f, hf, by simp [ht2]⟩
    have hleNat : Nat.ceil ((|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f)) ≤ lam0 :=
      le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem) (Nat.le_add_left _ _)
    have hceil : (|t3 f| + |t4 f| + |t5 f| + 1) / (-t2 f) ≤ (lam0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hleNat)
    have hmul : |t3 f| + |t4 f| + |t5 f| + 1 ≤ (lam0 : ℝ) * (-t2 f) :=
      (div_le_iff₀ hpos).mp hceil
    linarith
  let gapSum : ℕ := ∑ j : Fin k₂,
    if wInfR j ≠ 0 then Nat.ceil ((2 * |w0 j| + 1) / |wInfR j|) else 0
  let gap : ℕ := 1 + gapSum
  have hgap_pos : 0 < gap := by dsimp only [gap]; omega
  have hgap_bound : ∀ j : Fin k₂, wInfR j ≠ 0 → 2 * |w0 j| < (gap : ℝ) * |wInfR j| := by
    intro j hj
    have hpos : 0 < |wInfR j| := abs_pos.mpr hj
    have h1 : (if wInfR j ≠ 0 then Nat.ceil ((2 * |w0 j| + 1) / |wInfR j|) else 0) ≤ gapSum :=
      Finset.single_le_sum (f := fun r : Fin k₂ =>
        if wInfR r ≠ 0 then Nat.ceil ((2 * |w0 r| + 1) / |wInfR r|) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    have hleNat : Nat.ceil ((2 * |w0 j| + 1) / |wInfR j|) ≤ gap :=
      le_trans h1 (Nat.le_add_left _ _)
    have hceil : (2 * |w0 j| + 1) / |wInfR j| ≤ (gap : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hleNat)
    have hmul := (div_le_iff₀ hpos).mp hceil
    linarith
  let nextLam : ℕ → ℕ := fun prev =>
    prev + gap + (linForms.map fun f =>
      if t1 f < 0 then
        Nat.ceil (((prev : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f))
      else 0).sum
  let lam : ℕ → ℕ := iterNat lam0 nextLam
  have hlam_zero : lam 0 = lam0 := rfl
  have hlam_succ : ∀ n, lam (n + 1) = nextLam (lam n) := fun _ => rfl
  have hlam_step : ∀ n, lam n + gap ≤ lam (n + 1) := fun n => by
    rw [hlam_succ]
    exact Nat.le_add_right _ _
  have hlam_strictMono : StrictMono lam := strictMono_nat_of_lt_succ fun n => by
    have := hlam_step n
    omega
  have hlam_ge0 : ∀ n, lam0 ≤ lam n := fun n => by
    rw [← hlam_zero]
    exact hlam_strictMono.monotone (Nat.zero_le n)
  have hlam_bound : ∀ n, ∀ f ∈ linForms, t1 f < 0 →
      (lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| < (lam (n + 1) : ℝ) * (-t1 f) := by
    intro n f hf ht1
    have hpos : 0 < -t1 f := by linarith
    have hmem :
        Nat.ceil (((lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f)) ∈
        linForms.map (fun f =>
          if t1 f < 0 then
            Nat.ceil (((lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f))
          else 0) :=
      List.mem_map.mpr ⟨f, hf, by simp [ht1]⟩
    have hleNat :
        Nat.ceil (((lam n : ℝ) * max 0 (t2 f) + |t3 f| + |t4 f| + |t5 f| + 1) / (-t1 f)) ≤
          lam (n + 1) := by
      have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
      rw [hlam_succ]
      dsimp only [nextLam]
      omega
    have hceil := le_trans (Nat.le_ceil _) (show (Nat.ceil _ : ℝ) ≤ (lam (n + 1) : ℝ) by
      exact_mod_cast hleNat)
    have hmul := (div_le_iff₀ hpos).mp hceil
    linarith
  let v : ℕ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) := fun n =>
    (fun i => uZ i + (lam n : ℤ) * wInfZ i,
     fun j => uR j + (lam n : ℝ) * wInfR j + eps n * w0 j)
  rw [ramseyExists_iff]
  refine ⟨v, ?_, ?_⟩
  · intro i j hv
    by_contra hne
    have hlt_imp : ∀ a b, a < b → v a = v b → False := by
      intro a b hlt hvab
      have hRcase : ∀ (hR : wInfR ≠ 0), False := fun hR => by
        obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hR
        have hcoord : uR idx + (lam a : ℝ) * wInfR idx + eps a * w0 idx =
            uR idx + (lam b : ℝ) * wInfR idx + eps b * w0 idx :=
          congr_fun (congr_arg Prod.snd hvab) idx
        have h1 : ((lam b : ℝ) - (lam a : ℝ)) * wInfR idx = (eps a - eps b) * w0 idx := by linarith
        have hlamDiff : (gap : ℝ) ≤ (lam b : ℝ) - (lam a : ℝ) := by
          have hstep : lam a + gap ≤ lam b :=
            le_trans (hlam_step a) (hlam_strictMono.monotone (Nat.succ_le_of_lt hlt))
          have hstepR : (lam a : ℝ) + (gap : ℝ) ≤ (lam b : ℝ) := by exact_mod_cast hstep
          linarith
        have hgapB := hgap_bound idx hidx
        have hlhs : 2 * |w0 idx| < |((lam b : ℝ) - (lam a : ℝ)) * wInfR idx| := by
          rw [abs_mul, abs_of_nonneg (a := (lam b : ℝ) - (lam a : ℝ))
            (by linarith [show (0 : ℝ) < (gap : ℝ) by positivity])]
          calc
            2 * |w0 idx| < (gap : ℝ) * |wInfR idx| := hgapB
            _ ≤ ((lam b : ℝ) - (lam a : ℝ)) * |wInfR idx| :=
              mul_le_mul_of_nonneg_right hlamDiff (abs_nonneg _)
        have hrhs : |(eps a - eps b) * w0 idx| ≤ 2 * |w0 idx| := by
          rw [abs_mul]
          have hepsDiff : |eps a - eps b| ≤ 2 := by
            have ha0 := heps_pos a
            have hb0 := heps_pos b
            have ha1 : eps a ≤ 1 := le_trans (heps_le a) hε₀_le_one
            have hb1 : eps b ≤ 1 := le_trans (heps_le b) hε₀_le_one
            rw [abs_le]
            constructor <;> linarith
          exact mul_le_mul_of_nonneg_right hepsDiff (abs_nonneg _)
        rw [h1] at hlhs
        linarith
      rcases hdir with hZ | hR | h0
      · obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hZ
        have hcoord : uZ idx + (lam a : ℤ) * wInfZ idx = uZ idx + (lam b : ℤ) * wInfZ idx :=
          congr_fun (congr_arg Prod.fst hvab) idx
        have hmul : (lam a : ℤ) * wInfZ idx = (lam b : ℤ) * wInfZ idx := add_left_cancel hcoord
        have hlam_eq : (lam a : ℤ) = (lam b : ℤ) := mul_right_cancel₀ hidx hmul
        exact absurd (Int.ofNat.inj hlam_eq) (ne_of_lt (hlam_strictMono hlt))
      · exact hRcase hR
      · by_cases hR0 : wInfR = 0
        · obtain ⟨idx, hidx⟩ := Function.ne_iff.mp h0
          have hcoord : uR idx + (lam a : ℝ) * wInfR idx + eps a * w0 idx =
              uR idx + (lam b : ℝ) * wInfR idx + eps b * w0 idx :=
            congr_fun (congr_arg Prod.snd hvab) idx
          rw [hR0, Pi.zero_apply, mul_zero, mul_zero] at hcoord
          have hmul : eps a * w0 idx = eps b * w0 idx := by linarith
          have heq : eps a = eps b := mul_right_cancel₀ hidx hmul
          exact absurd heq (ne_of_gt (heps_strictAnti hlt))
        · exact hRcase hR0
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_imp i j hlt hv
    · exact hlt_imp j i hlt hv.symm
  · intro i j hij a ha
    have hElim := helim a ha
    have hLexLt : ∀ f ∈ linForms,
        (t1 f < 0 ∨ (t1 f = 0 ∧ (t2 f < 0 ∨ (t2 f = 0 ∧ (t3 f < 0 ∨
          (t3 f = 0 ∧ (t4 f < 0 ∨ (t4 f = 0 ∧ t5 f < 0)))))))) →
        f.evalDiff (v i) (v j) z < 0 := by
      intro f hf hlex
      rw [evalDiff_ansatz]
      change (lam j : ℝ) * t1 f + (lam i : ℝ) * t2 f + t3 f + eps i * t4 f + eps j * t5 f < 0
      rcases hlex with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩
      · have hjm : j = (j - 1) + 1 := by omega
        have hij' : i ≤ j - 1 := by omega
        have hli : (lam i : ℝ) ≤ (lam (j - 1) : ℝ) := by
          exact_mod_cast hlam_strictMono.monotone hij'
        have hB := hlam_bound (j - 1) f hf h1
        rw [← hjm] at hB
        have hterm2 : (lam i : ℝ) * t2 f ≤ (lam (j - 1) : ℝ) * max 0 (t2 f) := by
          calc
            (lam i : ℝ) * t2 f ≤ (lam i : ℝ) * max 0 (t2 f) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
            _ ≤ (lam (j - 1) : ℝ) * max 0 (t2 f) :=
              mul_le_mul_of_nonneg_right hli (le_max_left _ _)
        have hterm3 : t3 f ≤ |t3 f| := le_abs_self _
        have hterm4 : eps i * t4 f ≤ |t4 f| := by
          calc
            eps i * t4 f ≤ eps i * |t4 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos i).le
            _ ≤ 1 * |t4 f| :=
              mul_le_mul_of_nonneg_right (le_trans (heps_le i) hε₀_le_one) (abs_nonneg _)
            _ = |t4 f| := one_mul _
        have hterm5 : eps j * t5 f ≤ |t5 f| := by
          calc
            eps j * t5 f ≤ eps j * |t5 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le
            _ ≤ 1 * |t5 f| :=
              mul_le_mul_of_nonneg_right (le_trans (heps_le j) hε₀_le_one) (abs_nonneg _)
            _ = |t5 f| := one_mul _
        linarith
      · rw [h1, mul_zero, zero_add]
        have hli : (lam0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hlam_ge0 i
        have hB := hlam0_bound f hf h2
        have hterm2 : (lam i : ℝ) * (-t2 f) ≥ (lam0 : ℝ) * (-t2 f) :=
          mul_le_mul_of_nonneg_right hli (by linarith)
        have hterm3 : t3 f ≤ |t3 f| := le_abs_self _
        have hterm4 : eps i * t4 f ≤ |t4 f| := by
          calc
            eps i * t4 f ≤ eps i * |t4 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos i).le
            _ ≤ 1 * |t4 f| :=
              mul_le_mul_of_nonneg_right (le_trans (heps_le i) hε₀_le_one) (abs_nonneg _)
            _ = |t4 f| := one_mul _
        have hterm5 : eps j * t5 f ≤ |t5 f| := by
          calc
            eps j * t5 f ≤ eps j * |t5 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le
            _ ≤ 1 * |t5 f| :=
              mul_le_mul_of_nonneg_right (le_trans (heps_le j) hε₀_le_one) (abs_nonneg _)
            _ = |t5 f| := one_mul _
        linarith
      · rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add]
        have hB := hε₀_bound f hf h3
        have hterm4 : eps i * t4 f ≤ ε₀ * |t4 f| := by
          calc
            eps i * t4 f ≤ eps i * |t4 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos i).le
            _ ≤ ε₀ * |t4 f| := mul_le_mul_of_nonneg_right (heps_le i) (abs_nonneg _)
        have hterm5 : eps j * t5 f ≤ ε₀ * |t5 f| := by
          calc
            eps j * t5 f ≤ eps j * |t5 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le
            _ ≤ ε₀ * |t5 f| := mul_le_mul_of_nonneg_right (heps_le j) (abs_nonneg _)
        linarith
      · rw [h1, h2, h3, mul_zero, mul_zero, add_zero, add_zero, zero_add]
        have hB := hρ_bound f hf h4
        have hepsj : eps j ≤ eps i * ρ := by
          have hpow : ρ ^ j ≤ ρ ^ (i + 1) := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
            rw [pow_add]
            have hd : ρ ^ d ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
            simpa using mul_le_mul_of_nonneg_left hd (pow_nonneg hρ_pos.le (i + 1))
          calc
            eps j = ε₀ * ρ ^ j := rfl
            _ ≤ ε₀ * ρ ^ (i + 1) := mul_le_mul_of_nonneg_left hpow hε₀_pos.le
            _ = eps i * ρ := by simp [eps, pow_succ, mul_assoc]
        have hterm5 : eps j * t5 f ≤ eps i * (ρ * |t5 f|) := by
          calc
            eps j * t5 f ≤ eps j * |t5 f| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (heps_pos j).le
            _ ≤ (eps i * ρ) * |t5 f| := mul_le_mul_of_nonneg_right hepsj (abs_nonneg _)
            _ = eps i * (ρ * |t5 f|) := mul_assoc _ _ _
        have hstrict : eps i * (ρ * |t5 f|) < eps i * (-t4 f) :=
          mul_lt_mul_of_pos_left hB (heps_pos i)
        linarith
      · rw [h1, h2, h3, h4, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, zero_add]
        exact mul_neg_of_pos_of_neg (heps_pos j) h5
    cases a with
    | lt f =>
      simp only [LiraAtom.elim_lt, eval_lex5LtFormula, LiraLinForm.evalDiff_t1Expr,
        LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr, LiraLinForm.evalDiff_t4Expr,
        LiraLinForm.evalDiff_t5Expr] at hElim
      have hf : f ∈ linForms := List.mem_filterMap.mpr ⟨.lt f, ha, rfl⟩
      simp only [LiraAtom.eval_lt]
      exact hLexLt f hf hElim
    | le f =>
      simp only [LiraAtom.elim_le, eval_lex5LeFormula, LiraLinForm.evalDiff_t1Expr,
        LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr, LiraLinForm.evalDiff_t4Expr,
        LiraLinForm.evalDiff_t5Expr] at hElim
      have hf : f ∈ linForms := List.mem_filterMap.mpr ⟨.le f, ha, rfl⟩
      simp only [LiraAtom.eval_le]
      rcases hElim with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩
      · exact le_of_lt (hLexLt f hf (Or.inl h1))
      · exact le_of_lt (hLexLt f hf (Or.inr ⟨h1, Or.inl h2⟩))
      · exact le_of_lt (hLexLt f hf (Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩))
      · exact le_of_lt (hLexLt f hf (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inl h4⟩⟩⟩))
      · rw [evalDiff_ansatz]
        change (lam j : ℝ) * t1 f + (lam i : ℝ) * t2 f + t3 f + eps i * t4 f + eps j * t5 f ≤ 0
        dsimp only [t1, t2, t3, t4, t5]
        rw [h1, h2, h3, h4, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (heps_pos j).le h5
    | eq f =>
      simp only [LiraAtom.elim_eq, eval_lex5EqFormula, LiraLinForm.evalDiff_t1Expr,
        LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr, LiraLinForm.evalDiff_t4Expr,
        LiraLinForm.evalDiff_t5Expr] at hElim
      rcases hElim with ⟨h1, h2, h3, h4, h5⟩
      simp only [LiraAtom.eval_eq]
      rw [evalDiff_ansatz]
      change (lam j : ℝ) * t1 f + (lam i : ℝ) * t2 f + t3 f + eps i * t4 f + eps j * t5 f = 0
      dsimp only [t1, t2, t3, t4, t5]
      rw [h1, h2, h3, h4, h5]
      ring
    | dvd f =>
      simp only [LiraAtom.elim_dvd, QfLiraFormula.eval_atom, QfLiraAtom.eval_dvd,
        LiaModForm.evalSum_elimExpr, LiaModForm.elimExpr_modulus, LiraAtom.eval_dvd] at hElim ⊢
      have hmM : (f.modulus : ℤ) ∣ (M : ℤ) := by
        have h : (LiraAtom.dvd (k₂ := k₂) (p₂ := p₂) f).modulus.1 ∣ M.1 := hMod (.dvd f) ha
        rw [LiraAtom.modulus_dvd] at h
        exact_mod_cast h
      have hdiff : f.evalSum (v i).1 (v j).1 z.1 = f.evalSum uZ uZ z.1 +
          (lam i : ℤ) * (∑ r, f.aZ r * wInfZ r) + (lam j : ℤ) * (∑ r, f.bZ r * wInfZ r) := by
        simp only [LiaModForm.evalSum_eq, v, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have ha' : ∑ r, f.aZ r * ((lam i : ℤ) * wInfZ r) =
            ∑ r, (lam i : ℤ) * (f.aZ r * wInfZ r) := Finset.sum_congr rfl fun r _ => by ring
        have hb' : ∑ r, f.bZ r * ((lam j : ℤ) * wInfZ r) =
            ∑ r, (lam j : ℤ) * (f.bZ r * wInfZ r) := Finset.sum_congr rfl fun r _ => by ring
        rw [ha', hb']
        ring
      rw [hdiff]
      have hd1 : (f.modulus : ℤ) ∣ ∑ r, f.aZ r * wInfZ r :=
        Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (dvd_trans hmM (hdiv r)) _
      have hd2 : (f.modulus : ℤ) ∣ ∑ r, f.bZ r * wInfZ r :=
        Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (dvd_trans hmM (hdiv r)) _
      exact dvd_add (dvd_add hElim (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
    | notDvd f =>
      simp only [LiraAtom.elim_notDvd, QfLiraFormula.eval_atom, QfLiraAtom.eval_notDvd,
        LiaModForm.evalSum_elimExpr, LiaModForm.elimExpr_modulus, LiraAtom.eval_notDvd] at hElim ⊢
      have hmM : (f.modulus : ℤ) ∣ (M : ℤ) := by
        have h : (LiraAtom.notDvd (k₂ := k₂) (p₂ := p₂) f).modulus.1 ∣ M.1 := hMod (.notDvd f) ha
        rw [LiraAtom.modulus_notDvd] at h
        exact_mod_cast h
      have hdiff : f.evalSum (v i).1 (v j).1 z.1 = f.evalSum uZ uZ z.1 +
          (lam i : ℤ) * (∑ r, f.aZ r * wInfZ r) + (lam j : ℤ) * (∑ r, f.bZ r * wInfZ r) := by
        simp only [LiaModForm.evalSum_eq, v, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have ha' : ∑ r, f.aZ r * ((lam i : ℤ) * wInfZ r) =
            ∑ r, (lam i : ℤ) * (f.aZ r * wInfZ r) := Finset.sum_congr rfl fun r _ => by ring
        have hb' : ∑ r, f.bZ r * ((lam j : ℤ) * wInfZ r) =
            ∑ r, (lam j : ℤ) * (f.bZ r * wInfZ r) := Finset.sum_congr rfl fun r _ => by ring
        rw [ha', hb']
        ring
      intro hd
      rw [hdiff] at hd
      have hd1 : (f.modulus : ℤ) ∣ ∑ r, f.aZ r * wInfZ r :=
        Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (dvd_trans hmM (hdiv r)) _
      have hd2 : (f.modulus : ℤ) ∣ ∑ r, f.bZ r * wInfZ r :=
        Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (dvd_trans hmM (hdiv r)) _
      have hrest : (f.modulus : ℤ) ∣
          (lam i : ℤ) * (∑ r, f.aZ r * wInfZ r) + (lam j : ℤ) * (∑ r, f.bZ r * wInfZ r) :=
        dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
      rw [add_assoc] at hd
      exact hElim ((dvd_add_left hrest).mp hd)

end Papers.arxiv_2511_05323
