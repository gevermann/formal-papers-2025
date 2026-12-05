module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.ProjectionConstants

/-!
# Variational Tight-Frame Coherence Inequality and Attainment on `PiLp ∞ (Fin N)`

This module proves the Chalmers–Metcalf variational tight-frame coherence upper bound for every
finite-dimensional subspace `Y` of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)`, together with compactness and
attainment of the supremum over `1`-tight frames and unit `ℓ₂`-weights, for Tomasz Kobos,
*Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.relativeProjectionConstant_piLp_top_le_frame_coherence`:
  Chalmers–Metcalf trace bound by a `1`-tight frame in `EuclideanSpace 𝕜 (Fin n)` with unit
  `ℓ₂`-weights for every `n`-dimensional subspace of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)` (`1 ≤ n`).
- `Papers.arxiv_2505_24526.bddAbove_frame_coherence`: upper bound `n` on the finite tight-frame
  coherence set on `Fin N`.
- `Papers.arxiv_2505_24526.exists_isMax_frame_coherence`: attainment of the tight-frame
  coherence supremum on `Fin N` for `1 ≤ n ≤ N`.
- `Papers.arxiv_2505_24526.sSup_frame_coherence_of_isMax`: value of the supremum at a maximizer.

## Source correspondence

Corresponds to Section 1 (`\label{formula}`, lines 95–108) and Remark 2.1 (`\label{formula2}`,
lines 287–303) of `MaxProjConstRevised.tex`
(`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

/-! ### 1. Finite-Dimensional Helpers on `PiLp ∞ (Fin N)` -/

section Helpers

private lemma eq_bot_of_finrank_zero {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module.Finite 𝕜 E] {Y : Submodule 𝕜 E} (h : Module.finrank 𝕜 Y = 0) : Y = ⊥ := by
  have _ : Subsingleton Y := Module.finrank_zero_iff.mp h
  exact (Submodule.eq_bot_iff Y).mpr fun y hy ↦
    congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : Y) 0)

private lemma finrank_piLp_top_fin (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) = N := by
  rw [(WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).finrank_eq, Module.finrank_fin_fun]

private lemma piLp_top_eq_sum_single {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (z : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) :
    z = ∑ j : Fin N, z j • PiLp.single ∞ j (1 : 𝕜) := by
  ext i; simp [Pi.single_apply]

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : m ≤ n)
    (f : Fin n → M) :
    ∑ r : Fin n, f r =
      (∑ r : Fin m, f ⟨r.1, lt_of_lt_of_le r.2 hm⟩) +
        ∑ s : Fin (n - m), f ⟨m + s.1, by omega⟩ := by
  have hmn : m + (n - m) = n := by omega
  rw [← (finCongr hmn).sum_comp, Fin.sum_univ_add]; rfl

private lemma trace_eq_sum_orthonormal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {m : ℕ} {b : Fin m → E} (hb : Orthonormal 𝕜 b)
    (hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range b)) (T : E →ₗ[𝕜] E) :
    LinearMap.trace 𝕜 E T = ∑ r : Fin m, ⟪b r, T (b r)⟫_𝕜 := by
  classical
  let B : Module.Basis (Fin m) 𝕜 E := Module.Basis.mk hb.linearIndependent hspan
  rw [LinearMap.trace_eq_matrix_trace 𝕜 B T, Matrix.trace]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.mk_apply]
  have hsum : T (b r) = ∑ s : Fin m, B.repr (T (b r)) s • b s := by
    conv_lhs => rw [← B.sum_repr (T (b r))]
    simp only [B, Module.Basis.mk_apply]
  conv_rhs => rw [hsum, inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.mp hb]

private lemma exists_inj_not_mem_of_finrank {𝕜 V : Type*} [DivisionRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {N k : ℕ} (S : Finset (Fin N))
    (res : V →ₗ[𝕜] ({i : Fin N // i ∉ S} → 𝕜)) (hres : Function.Injective res)
    (hk : k ≤ Module.finrank 𝕜 V) :
    ∃ σ : Fin k → Fin N, Function.Injective σ ∧ ∀ s, σ s ∉ S := by
  classical
  let T_set := Finset.univ.filter (· ∉ S)
  let res' : V →ₗ[𝕜] (T_set → 𝕜) :=
    { toFun := fun v i ↦ res v ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
      map_add' := fun a b ↦ by ext i; exact congrFun (res.map_add a b) _
      map_smul' := fun c a ↦ by ext i; exact congrFun (res.map_smul c a) _ }
  have hres' : Function.Injective res' := fun a b h ↦ hres <| funext fun ⟨i, hi⟩ ↦
    congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hcard : k ≤ T_set.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hres'
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hle
    omega
  let eT : T_set ≃ Fin T_set.card :=
    (Fintype.equivFin T_set).trans (finCongr (Fintype.card_coe T_set))
  refine ⟨fun s ↦ (eT.symm (Fin.castLE hcard s)).1, fun s₁ s₂ hs ↦ ?_,
    fun s ↦ (Finset.mem_filter.mp (eT.symm (Fin.castLE hcard s)).2).2⟩
  exact Fin.ext (by simpa using congrArg Fin.val (eT.symm.injective (Subtype.ext hs)))

end Helpers

/-! ### 2. Chalmers–Metcalf Tight-Frame Inequality and Variational Attainment -/

section VariationalFormula

/-- For any `n`-dimensional subspace `Y` of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)` with `1 ≤ n`, there
exist a `1`-tight frame `u : Fin N → EuclideanSpace 𝕜 (Fin n)` and nonnegative weights
`t : Fin N → ℝ` with `∑ i, (t i) ^ 2 = 1` such that `Y.relativeProjectionConstant.toReal` is
at most `∑ i, ∑ j, t i * t j * ‖⟪u j, u i⟫_𝕜‖`. -/
theorem relativeProjectionConstant_piLp_top_le_frame_coherence {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : 1 ≤ n) (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)))
    (hdim : Module.finrank 𝕜 Y = n) :
    ∃ (u : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ),
      HasTightFrameConstant 𝕜 1 u ∧ (∀ i, 0 ≤ t i) ∧ (∑ i : Fin N, (t i) ^ 2 = 1) ∧
      Y.relativeProjectionConstant.toReal ≤
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
  classical
  have hn_le_N : n ≤ N :=
    hdim.symm.trans_le ((Submodule.finrank_le Y).trans_eq (finrank_piLp_top_fin 𝕜 N))
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨E, hE, hsum, htrace⟩ := Submodule.exists_chalmersMetcalf_piLp_top Y
  let t : Fin N → ℝ := fun i ↦ √‖E (PiLp.single ∞ i (1 : 𝕜))‖
  have ht_nonneg : ∀ i, 0 ≤ t i := fun i ↦ Real.sqrt_nonneg _
  have ht_sq : ∀ i, (t i) ^ 2 = ‖E (PiLp.single ∞ i (1 : 𝕜))‖ :=
    fun i ↦ Real.sq_sqrt (norm_nonneg _)
  have ht_norm : ∑ i : Fin N, (t i) ^ 2 = 1 := by simp_rw [ht_sq]; exact hsum
  let J : Y →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i ↦ (t i : 𝕜) * y.1 i
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }
  let V : Submodule 𝕜 Y := LinearMap.ker J
  have hV_ker : V ≤ LinearMap.ker (E.restrict hE) := by
    intro y hy; rw [LinearMap.mem_ker, Subtype.ext_iff]; change E y.1 = 0
    have hyJ := LinearMap.mem_ker.mp hy
    conv_lhs => rw [piLp_top_eq_sum_single y.1, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [map_smul]
    by_cases hiE : E (PiLp.single ∞ i (1 : 𝕜)) = 0
    · rw [hiE, smul_zero]
    · have hti_k : (t i : 𝕜) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (norm_pos_iff.mpr hiE)).ne'
      have hiJ : (t i : 𝕜) * y.1 i = 0 := congrArg (fun z : EuclideanSpace 𝕜 (Fin N) ↦ z i) hyJ
      rw [(mul_eq_zero.mp hiJ).resolve_left hti_k, zero_smul]
  have hV_comap : V ≤ V.comap (E.restrict hE) := fun y hy ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hV_ker hy)]; exact V.zero_mem
  let R : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) := LinearMap.range J
  let e : (Y ⧸ V) ≃ₗ[𝕜] R := J.quotKerEquivRange
  let E_R : R →ₗ[𝕜] R := e.conj (V.mapQ V (E.restrict hE) hV_comap)
  have htr_R : LinearMap.trace 𝕜 R E_R = ((Y.relativeProjectionConstant.toReal : ℝ) : 𝕜) := by
    rw [← htrace, ← LinearMap.trace_mapQ_eq_trace_of_le_ker V (E.restrict hE) hV_ker hV_comap]
    exact LinearMap.trace_conj' (V.mapQ V (E.restrict hE) hV_comap) e
  let m : ℕ := Module.finrank 𝕜 R
  have hm_add : m + Module.finrank 𝕜 V = n := by
    simpa [m, R, V, hdim] using LinearMap.finrank_range_add_finrank_ker J
  have hm_le : m ≤ n := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have _ : Subsingleton R := (Module.finrank_zero_iff (R := 𝕜) (M := R)).mp (by omega)
    have htr0 : LinearMap.trace 𝕜 R E_R = 0 := by simp [Subsingleton.elim E_R 0]
    rw [htr0] at htr_R
    have hrel0 : Y.relativeProjectionConstant.toReal = 0 := by exact_mod_cast htr_R.symm
    have _ : Nontrivial Y := (Module.finrank_pos_iff (R := 𝕜) (M := Y)).mp (by omega)
    have hlt : Y.relativeProjectionConstant < ⊤ :=
      Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top
    have h1r : 1 ≤ Y.relativeProjectionConstant.toReal := by
      simpa using ENNReal.toReal_mono hlt.ne Y.one_le_relativeProjectionConstant
    linarith
  let b : OrthonormalBasis (Fin m) 𝕜 R := stdOrthonormalBasis 𝕜 R
  choose x hx using fun r : Fin m ↦ (b r).2
  have hE_R_apply (r : Fin m) :
      (E_R (b r) : EuclideanSpace 𝕜 (Fin N)) = J ((E.restrict hE) (x r)) := by
    have he_inv : e.symm (b r) = V.mkQ (x r) := by
      apply e.injective; rw [e.apply_symm_apply]; apply Subtype.ext; exact (hx r).symm
    change (e (V.mapQ V (E.restrict hE) hV_comap (e.symm (b r))) : EuclideanSpace 𝕜 (Fin N)) = _
    rw [he_inv]
    change (e (V.mapQ V (E.restrict hE) hV_comap (Submodule.Quotient.mk (x r))) :
      EuclideanSpace 𝕜 (Fin N)) = _
    rw [Submodule.mapQ_apply]; rfl
  have htr_inner : ((Y.relativeProjectionConstant.toReal : ℝ) : 𝕜) =
      ∑ r : Fin m, ⟪J (x r), J ((E.restrict hE) (x r))⟫_𝕜 := by
    have hb_span : ⊤ ≤ Submodule.span 𝕜 (Set.range (b : Fin m → R)) := by
      rw [show Set.range (b : Fin m → R) = Set.range b.toBasis from rfl, b.toBasis.span_eq]
    rw [← htr_R, trace_eq_sum_orthonormal b.orthonormal hb_span E_R]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ⟪(b r : EuclideanSpace 𝕜 (Fin N)), (E_R (b r) : EuclideanSpace 𝕜 (Fin N))⟫_𝕜 = _
    rw [hx r, hE_R_apply r]
  let u₀ : Fin N → EuclideanSpace 𝕜 (Fin m) :=
    fun i ↦ WithLp.toLp 2 fun r : Fin m ↦ (t i : 𝕜) * conj ((x r).1 i)
  have hu₀_tight : HasTightFrameConstant 𝕜 1 u₀ := by
    rw [hasTightFrameConstant_fintype_iff]; intro z; ext r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    have hinner_u₀ (i : Fin N) : ⟪u₀ i, z⟫_𝕜 = ∑ s : Fin m, (t i : 𝕜) * (x s).1 i * z s := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [u₀, RCLike.inner_apply]; ring
    simp_rw [hinner_u₀, Finset.sum_mul]; rw [Finset.sum_comm]
    have hcol (s : Fin m) :
        ∑ i : Fin N, (t i : 𝕜) * (x s).1 i * z s * ((t i : 𝕜) * conj ((x r).1 i)) =
          ⟪J (x r), J (x s)⟫_𝕜 * z s := by
      rw [PiLp.inner_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [J, RCLike.inner_apply]; ring
    refine (Finset.sum_congr rfl fun s _ ↦ hcol s).trans ?_
    have hortho (s : Fin m) : ⟪J (x r), J (x s)⟫_𝕜 = if r = s then 1 else 0 := by
      have hbrs : ⟪b r, b s⟫_𝕜 = if r = s then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal r s
      change ⟪(b r : EuclideanSpace 𝕜 (Fin N)), (b s : EuclideanSpace 𝕜 (Fin N))⟫_𝕜 = _ at hbrs
      rw [hx r, hx s]; exact hbrs
    simp_rw [hortho]
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm]) (by simp)]; simp
  have hu₀_inner (j i : Fin N) :
      ⟪u₀ j, u₀ i⟫_𝕜 = (t j : 𝕜) * (t i : 𝕜) * ∑ r : Fin m, (x r).1 j * conj ((x r).1 i) := by
    rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [u₀, RCLike.inner_apply]; ring
  have htr_expand : ((Y.relativeProjectionConstant.toReal : ℝ) : 𝕜) =
      ∑ i : Fin N, ∑ j : Fin N, ((t i : 𝕜) ^ 2 * (E (PiLp.single ∞ j (1 : 𝕜))) i) *
        ∑ r : Fin m, conj ((x r).1 i) * (x r).1 j := by
    rw [htr_inner]
    have hterm (r : Fin m) : ⟪J (x r), J ((E.restrict hE) (x r))⟫_𝕜 =
        ∑ i : Fin N, ∑ j : Fin N, ((t i : 𝕜) ^ 2 * (E (PiLp.single ∞ j (1 : 𝕜))) i) *
          (conj ((x r).1 i) * (x r).1 j) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hEx : (E (x r).1) i =
          ∑ j : Fin N, (x r).1 j * (E (PiLp.single ∞ j (1 : 𝕜))) i := by
        conv_lhs => rw [piLp_top_eq_sum_single (x r).1, map_sum]
        simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [RCLike.inner_apply]; dsimp [J]
      rw [hEx, map_mul, RCLike.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
  have hle_u₀ : Y.relativeProjectionConstant.toReal ≤
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u₀ j, u₀ i⟫_𝕜‖ := by
    have hnorm_tr : Y.relativeProjectionConstant.toReal ≤
        ‖((Y.relativeProjectionConstant.toReal : ℝ) : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg]
    refine hnorm_tr.trans ?_; rw [htr_expand]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    by_cases hti : t i = 0
    · simp [hti]
    · by_cases hEj : E (PiLp.single ∞ j (1 : 𝕜)) = 0
      · have htj : t j = 0 := by simp [t, hEj]
        simp [hEj, htj]
      · have hti_pos : 0 < t i := lt_of_le_of_ne (ht_nonneg i) (Ne.symm hti)
        have htj_pos : 0 < t j := Real.sqrt_pos.mpr (norm_pos_iff.mpr hEj)
        have hti_k : (t i : 𝕜) ≠ 0 := by exact_mod_cast hti_pos.ne'
        have htj_k : (t j : 𝕜) ≠ 0 := by exact_mod_cast htj_pos.ne'
        have hrewrite :
            ((t i : 𝕜) ^ 2 * (E (PiLp.single ∞ j (1 : 𝕜))) i) *
                ∑ r : Fin m, conj ((x r).1 i) * (x r).1 j =
              (((t i : 𝕜) / (t j : 𝕜)) * (E (PiLp.single ∞ j (1 : 𝕜))) i) *
                ((t j : 𝕜) * (t i : 𝕜) * ∑ r : Fin m, (x r).1 j * conj ((x r).1 i)) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; field_simp [hti_k, htj_k]
        rw [hrewrite, ← hu₀_inner j i, norm_mul, norm_mul, norm_div, RCLike.norm_ofReal,
          RCLike.norm_ofReal, abs_of_pos hti_pos, abs_of_pos htj_pos]
        have hEj_coord : ‖(E (PiLp.single ∞ j (1 : 𝕜))) i‖ ≤ t j ^ 2 := by
          rw [ht_sq j]; exact PiLp.norm_apply_le _ i
        calc (t i / t j) * ‖(E (PiLp.single ∞ j (1 : 𝕜))) i‖ * ‖⟪u₀ j, u₀ i⟫_𝕜‖
            ≤ (t i / t j) * t j ^ 2 * ‖⟪u₀ j, u₀ i⟫_𝕜‖ := by gcongr
          _ = t i * t j * ‖⟪u₀ j, u₀ i⟫_𝕜‖ := by field_simp [htj_pos.ne']
  let S_nz : Finset (Fin N) := Finset.univ.filter fun i ↦ t i ≠ 0
  let res : V →ₗ[𝕜] ({i : Fin N // i ∉ S_nz} → 𝕜) :=
    { toFun := fun y i ↦ y.1.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
    apply Subtype.ext; apply Subtype.ext; ext i
    by_cases hi : i ∈ S_nz
    · have hti_k : (t i : 𝕜) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2
      have hiJ : (t i : 𝕜) * y.1.1 i = 0 :=
        congrArg (fun z : EuclideanSpace 𝕜 (Fin N) ↦ z i) (LinearMap.mem_ker.mp y.2)
      exact (mul_eq_zero.mp hiJ).resolve_left hti_k
    · exact congrFun (LinearMap.mem_ker.mp hy) ⟨i, hi⟩
  obtain ⟨σ, hσ_inj, hσ_not⟩ :=
    exists_inj_not_mem_of_finrank S_nz res hres_inj (by omega : n - m ≤ Module.finrank 𝕜 V)
  have hσ_zero (s : Fin (n - m)) : t (σ s) = 0 := by simpa [S_nz] using hσ_not s
  let u : Fin N → EuclideanSpace 𝕜 (Fin n) := fun i ↦ WithLp.toLp 2 fun r : Fin n ↦
    if hr : r.1 < m then u₀ i ⟨r.1, hr⟩ else if i = σ ⟨r.1 - m, by omega⟩ then 1 else 0
  have hu_ge (i : Fin N) (s : Fin (n - m)) :
      u i ⟨m + s.1, by omega⟩ = if i = σ s then 1 else 0 := by
    change (if hr : m + s.1 < m then u₀ i ⟨m + s.1, hr⟩
        else if i = σ ⟨m + s.1 - m, by omega⟩ then (1 : 𝕜) else 0) = _
    by_cases hr : m + s.1 < m
    · exact absurd hr (Nat.not_lt.mpr (Nat.le_add_right m s.1))
    · simp only [hr, ↓reduceDIte]
      rw [show ∀ h, (⟨m + s.1 - m, h⟩ : Fin (n - m)) = s from fun _ ↦
        Fin.ext (by dsimp; omega)]
  have hinner_u (i : Fin N) (z : EuclideanSpace 𝕜 (Fin n)) :
      ⟪u i, z⟫_𝕜 =
        if t i = 0 then ∑ s : Fin (n - m), if i = σ s then z ⟨m + s.1, by omega⟩ else 0
        else ⟪u₀ i, WithLp.toLp 2 fun r : Fin m ↦ z ⟨r.1, lt_of_lt_of_le r.2 hm_le⟩⟫_𝕜 := by
    rw [PiLp.inner_apply, sum_fin_split hm_le]
    by_cases hti : t i = 0
    · simp only [hti, ↓reduceIte]
      have hleft : ∑ r : Fin m,
          ⟪u i ⟨r.1, lt_of_lt_of_le r.2 hm_le⟩, z ⟨r.1, lt_of_lt_of_le r.2 hm_le⟩⟫_𝕜 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [u, u₀, r.2, hti]
      rw [hleft, zero_add]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hu_ge]; split_ifs <;> simp
    · simp only [hti, ↓reduceIte]
      have hright : ∑ s : Fin (n - m),
          ⟪u i ⟨m + s.1, by omega⟩, z ⟨m + s.1, by omega⟩⟫_𝕜 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          have hne : i ≠ σ s := fun h ↦ hti (h ▸ hσ_zero s)
          simp [hu_ge, hne]
      rw [hright, add_zero, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [u, r.2]
  have hu_tight : HasTightFrameConstant 𝕜 1 u := by
    rw [hasTightFrameConstant_fintype_iff]; intro z
    let z₀ : EuclideanSpace 𝕜 (Fin m) :=
      WithLp.toLp 2 fun r : Fin m ↦ z ⟨r.1, lt_of_lt_of_le r.2 hm_le⟩
    have hz₀ := (hasTightFrameConstant_fintype_iff.mp hu₀_tight) z₀
    ext r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    by_cases hr : r.1 < m
    · have hterm (i : Fin N) : ⟪u i, z⟫_𝕜 * u i r = ⟪u₀ i, z₀⟫_𝕜 * u₀ i ⟨r.1, hr⟩ := by
        rw [hinner_u i z]; by_cases hti : t i = 0 <;> simp [u, hr, hti, u₀, z₀]
      simp_rw [hterm]
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, one_mul, z₀] using
        congrArg (fun w : EuclideanSpace 𝕜 (Fin m) ↦ w ⟨r.1, hr⟩) hz₀
    · let s₀ : Fin (n - m) := ⟨r.1 - m, by omega⟩
      have hr_eq : (⟨m + s₀.1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [s₀]; omega)
      rw [Finset.sum_eq_single (σ s₀)]
      · rw [hinner_u (σ s₀) z]; simp only [hσ_zero s₀, ↓reduceIte]
        have hsum_s : (∑ s : Fin (n - m),
            if σ s₀ = σ s then z ⟨m + s.1, by omega⟩ else 0) = z r := by
          rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ by simp [hσ_inj.ne hs.symm])
            (fun hs ↦ (hs (Finset.mem_univ s₀)).elim)]
          simp [hr_eq]
        have hur : u (σ s₀) r = 1 := by simp [u, hr, s₀]
        rw [hsum_s, hur, mul_one]
      · intro i _ hi; simp [u, hr, s₀, hi]
      · intro hm'; exact (hm' (Finset.mem_univ (σ s₀))).elim
  have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ =
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u₀ j, u₀ i⟫_𝕜‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hti : t i = 0
    · simp [hti]
    · by_cases htj : t j = 0
      · simp [htj]
      · have hinner_eq : ⟪u j, u i⟫_𝕜 = ⟪u₀ j, u₀ i⟫_𝕜 := by
          rw [PiLp.inner_apply, sum_fin_split hm_le, PiLp.inner_apply]
          have hright : ∑ s : Fin (n - m),
              ⟪u j ⟨m + s.1, by omega⟩, u i ⟨m + s.1, by omega⟩⟫_𝕜 = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by
              have hne : i ≠ σ s := fun h ↦ hti (h ▸ hσ_zero s)
              simp [hu_ge, hne]
          rw [hright, add_zero]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [u, r.2]
        rw [hinner_eq]
  exact ⟨u, t, hu_tight, ht_nonneg, ht_norm, hle_u₀.trans_eq hsum_eq.symm⟩

/-- The finite tight-frame coherence set on `Fin N` is bounded above by `n`. -/
theorem bddAbove_frame_coherence (𝕜 : Type*) [RCLike 𝕜] (n N : ℕ) :
    BddAbove {r : ℝ | ∃ (u : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ),
      HasTightFrameConstant 𝕜 1 u ∧ (∀ i, 0 ≤ t i) ∧ (∑ i : Fin N, (t i) ^ 2 = 1) ∧
      r = ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖} := by
  refine ⟨n, ?_⟩
  rintro r ⟨u, t, hu, ht0, htn, rfl⟩
  have hcs_inner : (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) ≤
      (∑ i : Fin N, t i * ‖u i‖) ^ 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖
        ≤ ∑ i : Fin N, ∑ j : Fin N, t i * t j * (‖u j‖ * ‖u i‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (mul_nonneg (ht0 i) (ht0 j))
      _ = (∑ i : Fin N, t i * ‖u i‖) ^ 2 := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun i ↦ ‖u i‖)
  rw [htn, one_mul, hu.sum_norm_sq] at hcs
  exact hcs_inner.trans hcs

/-- Attainment of the variational tight-frame coherence supremum on `Fin N` (`1 ≤ n ≤ N`). -/
theorem exists_isMax_frame_coherence (𝕜 : Type*) [RCLike 𝕜] {n N : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ N) :
    ∃ (u : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ),
      HasTightFrameConstant 𝕜 1 u ∧ (∀ i, 0 ≤ t i) ∧ (∑ i : Fin N, (t i) ^ 2 = 1) ∧
      ∀ (u' : Fin N → EuclideanSpace 𝕜 (Fin n)) (t' : Fin N → ℝ),
        HasTightFrameConstant 𝕜 1 u' → (∀ i, 0 ≤ t' i) → (∑ i : Fin N, (t' i) ^ 2 = 1) →
        (∑ i : Fin N, ∑ j : Fin N, t' i * t' j * ‖⟪u' j, u' i⟫_𝕜‖) ≤
          ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
  classical
  let K : Set ((Fin N → EuclideanSpace 𝕜 (Fin n)) × (Fin N → ℝ)) :=
    {p | HasTightFrameConstant 𝕜 1 p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i : Fin N, (p.2 i) ^ 2 = 1}
  have hK_ne : K.Nonempty := by
    obtain ⟨_, u₀, hu₀, _⟩ := nonempty_quasimaxRelProjectionConstant_set 𝕜 hN
    let i₀ : Fin N := ⟨0, by omega⟩
    refine ⟨(u₀, Pi.single i₀ 1), hu₀, fun i ↦ by by_cases hi : i = i₀ <;> simp [hi], ?_⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
  let B₁ : Set (Fin N → EuclideanSpace 𝕜 (Fin n)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : EuclideanSpace 𝕜 (Fin n)) √(n : ℝ)
  let B₂ : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_sub : K ⊆ B₁ ×ˢ B₂ := by
    rintro ⟨u, t⟩ ⟨hu, ht0, htn⟩
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ ⟨ht0 i, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hle := Finset.single_le_sum (f := fun j : Fin N ↦ ‖u j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hu.sum_norm_sq] at hle; exact Real.le_sqrt_of_sq_le hle
    · have hle := Finset.single_le_sum (f := fun j : Fin N ↦ (t j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [htn] at hle; nlinarith [ht0 i]
  have hK_closed : IsClosed K := by
    have hK_eq : K =
        (⋂ x : EuclideanSpace 𝕜 (Fin n),
          {p | ∑ i : Fin N, (1 : 𝕜) • ⟪p.1 i, x⟫_𝕜 • p.1 i = x}) ∩
        (⋂ i : Fin N, {p | 0 ≤ p.2 i}) ∩ {p | ∑ i : Fin N, (p.2 i) ^ 2 = 1} := by
      ext ⟨u, t⟩
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        hasTightFrameConstant_fintype_iff, and_assoc]
    rw [hK_eq]
    refine ((isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hK_comp : IsCompact K :=
    ((isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 √(n : ℝ)).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset hK_closed hK_sub
  let F : ((Fin N → EuclideanSpace 𝕜 (Fin n)) × (Fin N → ℝ)) → ℝ :=
    fun p ↦ ∑ i : Fin N, ∑ j : Fin N, p.2 i * p.2 j * ‖⟪p.1 j, p.1 i⟫_𝕜‖
  obtain ⟨⟨u, t⟩, ⟨hu, ht0, htn⟩, hmax⟩ :=
    hK_comp.exists_isMaxOn hK_ne (by fun_prop : Continuous F).continuousOn
  exact ⟨u, t, hu, ht0, htn, fun u' t' hu' ht0' htn' ↦
    hmax (show (u', t') ∈ K from ⟨hu', ht0', htn'⟩)⟩

/-- Value of the finite tight-frame coherence supremum at a maximizing pair `(u, t)`. -/
theorem sSup_frame_coherence_of_isMax {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} {t : Fin N → ℝ}
    (hu : HasTightFrameConstant 𝕜 1 u) (ht0 : ∀ i, 0 ≤ t i) (htn : ∑ i : Fin N, (t i) ^ 2 = 1)
    (hmax : ∀ (u' : Fin N → EuclideanSpace 𝕜 (Fin n)) (t' : Fin N → ℝ),
      HasTightFrameConstant 𝕜 1 u' → (∀ i, 0 ≤ t' i) → (∑ i : Fin N, (t' i) ^ 2 = 1) →
      (∑ i : Fin N, ∑ j : Fin N, t' i * t' j * ‖⟪u' j, u' i⟫_𝕜‖) ≤
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) :
    sSup {r : ℝ | ∃ (u : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ),
      HasTightFrameConstant 𝕜 1 u ∧ (∀ i, 0 ≤ t i) ∧ (∑ i : Fin N, (t i) ^ 2 = 1) ∧
      r = ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖} =
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ :=
  le_antisymm
    (csSup_le ⟨_, u, t, hu, ht0, htn, rfl⟩ fun _ ⟨u', t', hu', ht0', htn', hr⟩ ↦
      hr ▸ hmax u' t' hu' ht0' htn')
    (le_csSup (bddAbove_frame_coherence 𝕜 n N) ⟨u, t, hu, ht0, htn, rfl⟩)

end VariationalFormula

end Papers.arxiv_2505_24526
