module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.TrajectoryBounds
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrder

/-!
# Assumption 2 Regularity and Localized Within-Domain Butcher Order Expansion

Defines literal Assumption 2 (`HasFlowTimeDeriv`) and localized joint `C^p` right-hand-side
regularity (`HasSmoothFlowRHS`), and develops within-domain Taylor and Faà di Bruno / Butcher
order expansions for explicit Runge–Kutta methods on `[0, h] ×ˢ s_t` for
*High-order BUG dynamical low-rank integrators based on explicit Runge--Kutta methods*
(`arXiv:2502.07040v7`).

## Main declarations

- `HasFlowTimeDeriv`, `HasFlowTimeDeriv.mk`, `HasFlowTimeDeriv.contDiffOn`.
- `HasSmoothFlowRHS`, `HasSmoothFlowRHS.mk`, `HasSmoothFlowRHS.contDiffOn`,
  `HasSmoothFlowRHS.of_contDiff`, `HasSmoothFlowRHS.of_le`.
- `elemDiffWithin`, `elemDiffWithinMajorant`, `norm_elemDiffWithin_le_majorant`,
  `continuousOn_elemDiffWithinMajorant`, `contDiffOn_explicitStages_within`,
  `norm_explicitStep_local_error_within_le`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Papers.arxiv_2502_07040

/-! ### 1. Assumption 2 -/

section StandingAssumptions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Literal Assumption 2 (`\label{theo:A2}`, `main.tex:542-545`)**: continuous time derivatives
of order up to `p` of `t ↦ exactFlow F T 0 t X` on `[0, T]` for every `X : Matrix ι κ ℝ`. -/
def HasFlowTimeDeriv (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (T : ℝ) (p : ℕ) : Prop :=
  ∀ X : Matrix ι κ ℝ, ContDiffOn ℝ p (fun t ↦ exactFlow F T 0 t X) (Set.Icc 0 T)

lemma HasFlowTimeDeriv.mk {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T : ℝ} {p : ℕ}
    (h : ∀ X : Matrix ι κ ℝ, ContDiffOn ℝ p (fun t ↦ exactFlow F T 0 t X) (Set.Icc 0 T)) :
    HasFlowTimeDeriv F T p := h

lemma HasFlowTimeDeriv.contDiffOn {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T : ℝ} {p : ℕ}
    (hF : HasFlowTimeDeriv F T p) (X : Matrix ι κ ℝ) :
    ContDiffOn ℝ p (fun t ↦ exactFlow F T 0 t X) (Set.Icc 0 T) := hF X

/-- **Localized Assumption 2**: joint `C^p` smoothness of `Function.uncurry F`
on `[0, T] ×ˢ Set.univ`. -/
def HasSmoothFlowRHS (p : ℕ) (T : ℝ) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) : Prop :=
  ContDiffOn ℝ p (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ)

lemma HasSmoothFlowRHS.mk {p : ℕ} {T : ℝ} {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    (h : ContDiffOn ℝ p (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ)) :
    HasSmoothFlowRHS p T F := h

lemma HasSmoothFlowRHS.contDiffOn {p : ℕ} {T : ℝ} {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    (hF : HasSmoothFlowRHS p T F) :
    ContDiffOn ℝ p (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ) := hF

/-- Global `C^p` smoothness of `Function.uncurry F` implies `HasSmoothFlowRHS p T F`. -/
lemma HasSmoothFlowRHS.of_contDiff {p : ℕ} {T : ℝ} {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    (h : ContDiff ℝ p (Function.uncurry F)) : HasSmoothFlowRHS p T F := h.contDiffOn

lemma HasSmoothFlowRHS.of_le {p q : ℕ} {T : ℝ} {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    (hF : HasSmoothFlowRHS p T F) (hqp : q ≤ p) : HasSmoothFlowRHS q T F :=
  ContDiffOn.of_le hF (by exact_mod_cast hqp)

end StandingAssumptions

/-! ### 2. Within-Domain Elementary Differentials and Butcher Order Remainder -/

section LocalizedButcher

/-- Within-domain elementary differential associated with a Faà di Bruno tree `τ`. -/
noncomputable def elemDiffWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (s : Set E) : ∀ {q : ℕ}, ButcherTableau.FaaTree q → E → E
  | _, .mk c ch, y =>
    iteratedFDerivWithin ℝ c.length G s y (fun j ↦ elemDiffWithin G s (ch j) y)

/-- Scalar norm majorant of `elemDiffWithin G s τ y`. -/
noncomputable def elemDiffWithinMajorant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : E → E) (s : Set E) : ∀ {q : ℕ}, ButcherTableau.FaaTree q → E → ℝ
  | _, .mk c ch, y =>
    ‖iteratedFDerivWithin ℝ c.length G s y‖ *
      ∏ j : Fin c.length, elemDiffWithinMajorant G s (ch j) y

lemma norm_elemDiffWithin_le_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (s : Set E) :
    ∀ {q : ℕ} (τ : ButcherTableau.FaaTree q) (y : E),
      ‖elemDiffWithin G s τ y‖ ≤ elemDiffWithinMajorant G s τ y
  | _, .mk c ch, y => by
    rw [elemDiffWithin, elemDiffWithinMajorant]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    gcongr with j; exact norm_elemDiffWithin_le_majorant G s (ch j) y

private lemma continuousOn_prod_fin {E : Type*} [TopologicalSpace E] {n : ℕ} {s : Set E}
    (f : Fin n → E → ℝ) (hf : ∀ j : Fin n, ContinuousOn (f j) s) :
    ContinuousOn (fun y : E ↦ ∏ j : Fin n, f j y) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ n ih =>
    simp_rw [Fin.prod_univ_castSucc]
    exact (ih (fun j ↦ f j.castSucc) fun j ↦ hf j.castSucc).mul (hf (Fin.last n))

lemma continuousOn_elemDiffWithinMajorant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} {G : E → E} {s : Set E}
    (hG : ContDiffOn ℝ p G s) (hs : UniqueDiffOn ℝ s) :
    ∀ {q : ℕ} (τ : ButcherTableau.FaaTree q), q ≤ p + 1 →
      ContinuousOn (elemDiffWithinMajorant G s τ) s
  | _, .mk c ch, hq => by
    have hcl : c.length ≤ p := c.length_le.trans (Nat.le_of_succ_le_succ hq)
    have h1 : ContinuousOn (fun y : E ↦ ‖iteratedFDerivWithin ℝ c.length G s y‖) s :=
      (hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast hcl) hs).norm
    have h2 : ContinuousOn
        (fun y : E ↦ ∏ j : Fin c.length, elemDiffWithinMajorant G s (ch j) y) s :=
      continuousOn_prod_fin _ fun j ↦
        continuousOn_elemDiffWithinMajorant hG hs (ch j) ((c.partSize_le j).trans (by omega))
    exact h1.mul h2

lemma contDiffOn_explicitStages_within {s p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {G : E → E} {s_t : Set E} {s_u : Set ℝ}
    (hG : ContDiffOn ℝ p G s_t) (y₀ : E)
    (hmaps : ∀ i : Fin s, Set.MapsTo (fun u : ℝ ↦ T.explicitStages G u y₀ i) s_u s_t)
    (i : Fin s) :
    ContDiffOn ℝ p (fun u : ℝ ↦ T.explicitStages G u y₀ i) s_u := by
  suffices hrec : ∀ n : ℕ, ∀ m : Fin s, m.1 = n →
      ContDiffOn ℝ p (fun u : ℝ ↦ T.explicitStages G u y₀ m) s_u from hrec i.1 i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    have heq : (fun u : ℝ ↦ T.explicitStages G u y₀ m) = fun u : ℝ ↦
        y₀ + u • ∑ j : Fin s,
          if j.1 < m.1 then T.matrix m j • G (T.explicitStages G u y₀ j) else 0 := by
      ext u; exact T.explicitStages_apply G u y₀ m
    rw [heq]
    refine contDiffOn_const.add (contDiffOn_id.smul (ContDiffOn.sum fun j _ ↦ ?_))
    by_cases hj : j.1 < m.1
    · simp only [hj, ↓reduceIte]
      exact contDiffOn_const.smul (hG.comp (ih j.1 (hm ▸ hj) j rfl) (hmaps j))
    · simp only [hj, ↓reduceIte]; exact contDiffOn_const

private lemma iteratedDerivWithin_comp_eq_sum_elemDiffWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} {G : E → E} {γ : ℝ → E} {s_dom : Set ℝ} {s_t : Set E}
    (hG : ContDiffOn ℝ p G s_t) (hs_t : UniqueDiffOn ℝ s_t)
    (hγ_cd : ContDiffOn ℝ p γ s_dom) (hs_dom : UniqueDiffOn ℝ s_dom)
    (hmaps : Set.MapsTo γ s_dom s_t)
    (hγ_ode : ∀ τ ∈ s_dom, HasDerivWithinAt γ (G (γ τ)) s_dom τ) :
    ∀ {r : ℕ}, r ≤ p → ∀ τ ∈ s_dom,
      iteratedDerivWithin r (G ∘ γ) s_dom τ =
        ∑ t : ButcherTableau.FaaTree (r + 1), elemDiffWithin G s_t t (γ τ) := by
  have hderiv_eq : Set.EqOn (derivWithin γ s_dom) (G ∘ γ) s_dom := fun τ hτ ↦
    (hγ_ode τ hτ).derivWithin (hs_dom τ hτ)
  have hγ_succ : ∀ k : ℕ, ∀ τ ∈ s_dom,
      iteratedDerivWithin (k + 1) γ s_dom τ = iteratedDerivWithin k (G ∘ γ) s_dom τ :=
    fun k τ hτ ↦ by rw [iteratedDerivWithin_succ']; exact iteratedDerivWithin_congr hderiv_eq hτ
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrp τ hτ
    have hfaa := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
      (t := s_t) (n := (p : ℕ∞ω)) (i := r)
      (hG (γ τ) (hmaps hτ)) (hγ_cd τ hτ) hs_t hs_dom hτ hmaps (by exact_mod_cast hrp)
    rw [hfaa, ← (ButcherTableau.FaaTree.equivSigma r).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun j : Fin c.length ↦ iteratedDerivWithin (c.partSize j) γ s_dom τ) =
        fun j : Fin c.length ↦
          ∑ t : ButcherTableau.FaaTree (c.partSize j), elemDiffWithin G s_t t (γ τ) := by
      ext j; have hpos := c.partSize_pos j; have hle := c.partSize_le j
      have hsub_add : c.partSize j - 1 + 1 = c.partSize j := Nat.sub_add_cancel hpos
      rw [← hsub_add, hγ_succ (c.partSize j - 1) τ hτ,
        ih (c.partSize j - 1) (by omega) (by omega) τ hτ]
    rw [harg]
    change (iteratedFDerivWithin ℝ c.length G s_t (γ τ)).toMultilinearMap
      (fun j ↦ ∑ t : ButcherTableau.FaaTree (c.partSize j), elemDiffWithin G s_t t (γ τ)) = _
    rw [(iteratedFDerivWithin ℝ c.length G s_t (γ τ)).toMultilinearMap.map_sum]; rfl

lemma iteratedDerivWithin_id_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : ℝ → E} {s : Set ℝ} {u : ℝ} (hu : u ∈ s) (hs : UniqueDiffOn ℝ s)
    (hg : ContDiffWithinAt ℝ ((m + 1 : ℕ) : ℕ∞ω) g s u) :
    iteratedDerivWithin (m + 1) (fun x : ℝ ↦ x • g x) s u =
      u • iteratedDerivWithin (m + 1) g s u +
        ((m + 1 : ℕ) : ℝ) • iteratedDerivWithin m g s u := by
  have hsmul := iteratedDerivWithin_smul (𝕜 := ℝ) (𝔸 := ℝ) (F := E) (n := m + 1)
    (f := id) (g := g) hu hs (contDiff_id.contDiffAt.contDiffWithinAt) hg
  change iteratedDerivWithin (m + 1) ((id : ℝ → ℝ) • g) s u = _
  rw [hsmul, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range m, ((m + 1).choose (k + 1 + 1)) •
      iteratedDerivWithin (k + 1 + 1) (id : ℝ → ℝ) s u •
        iteratedDerivWithin (m + 1 - (k + 1 + 1)) g s u = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [iteratedDerivWithin_id hu hs]; simp
  rw [htail, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    iteratedDerivWithin_id hu hs, iteratedDerivWithin_id hu hs]
  simp only [Nat.succ_ne_zero, ↓reduceIte, one_smul, Nat.sub_zero, zero_add, Nat.add_sub_cancel]
  rw [← Nat.cast_smul_eq_nsmul ℝ (m + 1), add_comm]

private lemma iteratedDerivWithin_explicitStageSlope_zero {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit)
    {p : ℕ} {G : E → E} {s_t : Set E} (hG : ContDiffOn ℝ p G s_t) (hs_t : UniqueDiffOn ℝ s_t)
    {h : ℝ} (hh : 0 < h) (y₀ : E)
    (hmaps : ∀ i : Fin s, Set.MapsTo (fun u : ℝ ↦ T.explicitStages G u y₀ i) (Set.Icc 0 h) s_t) :
    ∀ {r : ℕ}, r ≤ p → ∀ i : Fin s,
      iteratedDerivWithin r (fun u : ℝ ↦ G (T.explicitStages G u y₀ i)) (Set.Icc 0 h) 0 =
        ∑ τ : ButcherTableau.FaaTree (r + 1),
          ((τ.slopeCoeff : ℝ) * T.faaStageWeight τ i) • elemDiffWithin G s_t τ y₀ := by
  have hs_u : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) h) := uniqueDiffOn_Icc hh
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) h := ⟨le_rfl, hh.le⟩
  have hstage_cd := contDiffOn_explicitStages_within T hG y₀ hmaps
  have hK_cd : ∀ k : Fin s, ContDiffOn ℝ p (fun u : ℝ ↦ G (T.explicitStages G u y₀ k))
      (Set.Icc 0 h) := fun k ↦ hG.comp (hstage_cd k) (hmaps k)
  have hstage_eq : ∀ i : Fin s, ∀ u : ℝ, T.explicitStages G u y₀ i =
      y₀ + u • ∑ k : Fin s, T.matrix i k • G (T.explicitStages G u y₀ k) := fun i u ↦
    (T.isStageSolution_iff_forall.mp (T.isStageSolution_explicitStages hT G u y₀) i).symm
  have hstage_deriv : ∀ m : ℕ, m + 1 ≤ p → ∀ i : Fin s,
      iteratedDerivWithin (m + 1) (fun u : ℝ ↦ T.explicitStages G u y₀ i) (Set.Icc 0 h) 0 =
        ((m + 1 : ℕ) : ℝ) • ∑ k : Fin s,
          T.matrix i k • iteratedDerivWithin m
            (fun u : ℝ ↦ G (T.explicitStages G u y₀ k)) (Set.Icc 0 h) 0 := by
    intro m hmp i
    let f_k : Fin s → ℝ → E := fun k u ↦ T.matrix i k • G (T.explicitStages G u y₀ k)
    have hfk_cd : ∀ k : Fin s, ContDiffOn ℝ p (f_k k) (Set.Icc 0 h) :=
      fun k ↦ contDiffOn_const.smul (hK_cd k)
    have hsum_cd : ContDiffOn ℝ p (fun u : ℝ ↦ ∑ k : Fin s, f_k k u) (Set.Icc 0 h) :=
      ContDiffOn.sum fun k _ ↦ hfk_cd k
    rw [funext (hstage_eq i), iteratedDerivWithin_const_add (Nat.succ_pos m),
      iteratedDerivWithin_id_smul h0_mem hs_u ((hsum_cd.of_le (by exact_mod_cast hmp)) 0 h0_mem),
      zero_smul, zero_add, iteratedDerivWithin_fun_sum h0_mem hs_u fun k _ ↦
        ((hfk_cd k).of_le (by exact_mod_cast (by omega : m ≤ p))) 0 h0_mem]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ iteratedDerivWithin_fun_const_smul_field _ _)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrp i
    have hfaa := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
      (t := s_t) (n := (p : ℕ∞ω)) (i := r)
      (hG (T.explicitStages G 0 y₀ i) (hmaps i h0_mem))
      ((hstage_cd i) 0 h0_mem) hs_t hs_u h0_mem (hmaps i) (by exact_mod_cast hrp)
    change iteratedDerivWithin r (G ∘ fun u : ℝ ↦ T.explicitStages G u y₀ i) (Set.Icc 0 h) 0 = _
    rw [hfaa, T.explicitStages_zero_step G y₀ i,
      ← (ButcherTableau.FaaTree.equivSigma r).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun j : Fin c.length ↦
          iteratedDerivWithin (c.partSize j)
            (fun u : ℝ ↦ T.explicitStages G u y₀ i) (Set.Icc 0 h) 0) =
        fun j : Fin c.length ↦ ∑ τ : ButcherTableau.FaaTree (c.partSize j),
          (((c.partSize j * τ.slopeCoeff : ℕ) : ℝ) *
            ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ k) • elemDiffWithin G s_t τ y₀ := by
      ext j; have hpos := c.partSize_pos j; have hle := c.partSize_le j
      have hsub : c.partSize j - 1 + 1 = c.partSize j := Nat.sub_add_cancel hpos
      conv_lhs => rw [← hsub, hstage_deriv (c.partSize j - 1) (by omega) i]
      have hsum_k : (∑ k : Fin s, T.matrix i k • iteratedDerivWithin (c.partSize j - 1)
            (fun u : ℝ ↦ G (T.explicitStages G u y₀ k)) (Set.Icc 0 h) 0) =
          ∑ k : Fin s, T.matrix i k • ∑ τ : ButcherTableau.FaaTree (c.partSize j),
            ((τ.slopeCoeff : ℝ) * T.faaStageWeight τ k) • elemDiffWithin G s_t τ y₀ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [ih (c.partSize j - 1) (by omega) (by omega) k, hsub]
      rw [hsum_k, hsub]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1; rw [Nat.cast_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [harg]
    change (iteratedFDerivWithin ℝ c.length G s_t y₀).toMultilinearMap
        (fun j ↦ ∑ τ : ButcherTableau.FaaTree (c.partSize j),
          (((c.partSize j * τ.slopeCoeff : ℕ) : ℝ) *
            ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ k) • elemDiffWithin G s_t τ y₀) = _
    rw [(iteratedFDerivWithin ℝ c.length G s_t y₀).toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun ch _ ↦ ?_
    rw [(iteratedFDerivWithin ℝ c.length G s_t y₀).toMultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [Finset.prod_mul_distrib, ← Nat.cast_prod]; rfl

private lemma iteratedDerivWithin_explicitIncrement_zero_of_hasFaaButcherOrder {s : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s}
    (hT : T.IsExplicit) {p : ℕ} (hord : T.HasFaaButcherOrder p)
    {G : E → E} {s_t : Set E} (hG : ContDiffOn ℝ p G s_t) (hs_t : UniqueDiffOn ℝ s_t)
    {h : ℝ} (hh : 0 < h) (y₀ : E)
    (hmaps : ∀ i : Fin s, Set.MapsTo (fun u : ℝ ↦ T.explicitStages G u y₀ i) (Set.Icc 0 h) s_t)
    {r : ℕ} (hr : r < p) :
    iteratedDerivWithin r
        (fun u : ℝ ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u y₀ i)) (Set.Icc 0 h) 0 =
      (((r + 1 : ℕ) : ℝ))⁻¹ •
        ∑ τ : ButcherTableau.FaaTree (r + 1), elemDiffWithin G s_t τ y₀ := by
  have hs_u : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) h) := uniqueDiffOn_Icc hh
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) h := ⟨le_rfl, hh.le⟩
  have hcd := contDiffOn_explicitStages_within T hG y₀ hmaps
  have hterm_cd : ∀ i : Fin s, ContDiffWithinAt ℝ (r : ℕ∞ω)
      (fun u : ℝ ↦ T.weights i • G (T.explicitStages G u y₀ i)) (Set.Icc 0 h) 0 := fun i ↦
    ((contDiffOn_const.smul (hG.comp (hcd i) (hmaps i))).of_le
      (by exact_mod_cast hr.le)) 0 h0_mem
  rw [iteratedDerivWithin_fun_sum h0_mem hs_u fun i _ ↦ hterm_cd i]
  have hsum_eq : (∑ i : Fin s, iteratedDerivWithin r
        (fun u : ℝ ↦ T.weights i • G (T.explicitStages G u y₀ i)) (Set.Icc 0 h) 0) =
      ∑ i : Fin s, T.weights i • ∑ τ : ButcherTableau.FaaTree (r + 1),
        ((τ.slopeCoeff : ℝ) * T.faaStageWeight τ i) • elemDiffWithin G s_t τ y₀ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [iteratedDerivWithin_fun_const_smul_field,
        iteratedDerivWithin_explicitStageSlope_zero hT hG hs_t hh y₀ hmaps hr.le i]
  rw [hsum_eq]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.sum_smul]
  have htree := hord.2 (r + 1) (by omega) (by omega) τ
  have hdens : ((r + 1 : ℕ) : ℝ) * (τ.slopeCoeff : ℝ) = (τ.density : ℝ) := by
    exact_mod_cast ButcherTableau.FaaTree.succ_mul_slopeCoeff_eq_density τ
  have hsc_ne : (τ.slopeCoeff : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ButcherTableau.FaaTree.slopeCoeff_pos τ).ne'
  have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  congr 1
  calc ∑ i : Fin s, T.weights i * ((τ.slopeCoeff : ℝ) * T.faaStageWeight τ i)
      = (τ.slopeCoeff : ℝ) * T.faaTreeWeight τ := by
          rw [ButcherTableau.faaTreeWeight_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (τ.slopeCoeff : ℝ) * ((τ.density : ℝ))⁻¹ := by rw [htree]
    _ = ((r + 1 : ℕ) : ℝ)⁻¹ := by rw [← hdens]; field_simp [hsc_ne, hr_ne]

private lemma norm_le_of_hasDerivWithinAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B : ℝ} {k : ℕ} {h : ℝ} (hh : 0 < h) (hG0 : G 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt G (G' u) (Set.Icc 0 h) u)
    (hbound : ∀ u ∈ Set.Icc 0 h, ‖G' u‖ ≤ B * ((h - u) ^ k / (k.factorial : ℝ))) :
    ‖G h‖ ≤ B / ((k + 1).factorial : ℝ) * h ^ (k + 1) := by
  let maj : ℝ → ℝ := fun s ↦ B * (h ^ (k + 1) - (h - s) ^ (k + 1)) / ((k + 1).factorial : ℝ)
  have hmaj : ∀ u, HasDerivAt maj (B * ((h - u) ^ k / (k.factorial : ℝ))) u := fun u ↦ by
    refine ((((hasDerivAt_const u (h ^ (k + 1))).sub
      (((hasDerivAt_id u).const_sub h).pow (k + 1))).const_mul B).div_const
      ((k + 1).factorial : ℝ)).congr_deriv ?_
    dsimp only [id]; rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp; ring
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, maj]) hmaj (fun u hu ↦ hbound u ⟨hu.1, hu.2.le⟩) ⟨hh.le, le_rfl⟩
  exact hle.trans_eq (by simp [maj, sub_self, zero_pow (Nat.succ_ne_zero k), div_mul_eq_mul_div])

private lemma hasDerivAt_sub_pow_div_factorial (h : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (h - s) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-((h - u) ^ k / (k.factorial : ℝ))) u := by
  refine ((((hasDerivAt_id u).const_sub h).pow (k + 1)).div_const
    ((k + 1).factorial : ℝ)).congr_deriv ?_
  dsimp only [id]; rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp

private lemma hasDerivWithinAt_taylor_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : ℝ → E) (h : ℝ) (hh : 0 < h) :
    ∀ (m : ℕ), ContDiffOn ℝ (m + 1) Ψ (Set.Icc 0 h) → ∀ u ∈ Set.Icc 0 h,
      HasDerivWithinAt
        (fun s ↦ ∑ r ∈ Finset.range (m + 1),
          ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) s)
        (((h - u) ^ m / (m.factorial : ℝ)) • iteratedDerivWithin (m + 1) Ψ (Set.Icc 0 h) u)
        (Set.Icc 0 h) u
  | 0, hΨ, u, hu => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, iteratedDerivWithin_zero, iteratedDerivWithin_one]
    exact (hΨ.differentiableOn (by norm_num) u hu).hasDerivWithinAt
  | m + 1, hΨ, u, hu => by
    have ih := hasDerivWithinAt_taylor_within Ψ h hh m (hΨ.of_le (by norm_cast; omega)) u hu
    have hlt : (((m + 1 : ℕ) : ℕ∞ω)) < ((m + 1 : ℕ) : ℕ∞ω) + 1 := by
      rw [show ((m + 1 : ℕ) : ℕ∞ω) + 1 = ((m + 1 + 1 : ℕ) : ℕ∞ω) by norm_cast]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have hder : HasDerivWithinAt (iteratedDerivWithin (m + 1) Ψ (Set.Icc 0 h))
        (iteratedDerivWithin (m + 2) Ψ (Set.Icc 0 h) u) (Set.Icc 0 h) u := by
      rw [show m + 2 = (m + 1) + 1 from rfl, iteratedDerivWithin_succ (n := m + 1)]
      exact (hΨ.differentiableOn_iteratedDerivWithin hlt
        (uniqueDiffOn_Icc hh) u hu).hasDerivWithinAt
    have hsum_fn : (fun s ↦ ∑ r ∈ Finset.range (m + 2),
          ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) s) =
        fun s ↦ (∑ r ∈ Finset.range (m + 1),
          ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) s) +
          ((h - s) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
            iteratedDerivWithin (m + 1) Ψ (Set.Icc 0 h) s := by
      ext s; exact Finset.sum_range_succ _ (m + 1)
    rw [hsum_fn]
    exact (ih.add ((hasDerivAt_sub_pow_div_factorial h m u).hasDerivWithinAt.smul
      hder)).congr_deriv (by rw [neg_smul]; abel)

private lemma norm_within_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → E} {h M : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hΨ : ContDiffOn ℝ p Ψ (Set.Icc 0 h))
    (hM : ∀ u ∈ Set.Icc 0 h, ‖iteratedDerivWithin p Ψ (Set.Icc 0 h) u‖ ≤ M) :
    ‖h • Ψ h - ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) 0‖ ≤
      M / (p.factorial : ℝ) * h ^ (p + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨m, rfl⟩
  let Q : ℝ → E := fun s ↦ ∑ r ∈ Finset.range (m + 1),
    ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) s
  have hQh : Q h = Ψ h := by
    dsimp only [Q]; rw [Finset.sum_eq_single 0] <;> simp_all
  have hQ_bound := norm_le_of_hasDerivWithinAt_le (G := fun s ↦ Q s - Q 0) (B := M) (k := m) hh
    (sub_self _) (fun u hu ↦ (hasDerivWithinAt_taylor_within Ψ h hh m hΨ u hu).sub_const (Q 0))
    fun u hu ↦ by
      have hc : 0 ≤ (h - u) ^ m / (m.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) m) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM u hu) hc
  rw [hQh] at hQ_bound
  have hmul : h • (Ψ h - Q 0) = h • Ψ h - ∑ r ∈ Finset.range (m + 1),
      (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) 0 := by
    rw [smul_sub]; congr 1; dsimp only [Q]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [sub_zero, smul_smul, ← mul_div_assoc, pow_succ']
  rw [← hmul, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hQ_bound hh.le).trans_eq (by rw [pow_succ _ (m + 1)]; ring)

private lemma hasDerivWithinAt_ode_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ Ξ : ℝ → E} {h : ℝ} (hh : 0 < h)
    (hγ_ode : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt γ (Ξ u) (Set.Icc 0 h) u) :
    ∀ (k : ℕ), ContDiffOn ℝ k Ξ (Set.Icc 0 h) → ∀ u ∈ Set.Icc 0 h,
      HasDerivWithinAt
        (fun s ↦ γ s + ∑ r ∈ Finset.range k,
          ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s)
        (((h - u) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k Ξ (Set.Icc 0 h) u)
        (Set.Icc 0 h) u
  | 0, _, u, hu => by simpa using hγ_ode u hu
  | k + 1, hΞ, u, hu => by
    have ih := hasDerivWithinAt_ode_taylor hh hγ_ode k (hΞ.of_le (by norm_cast; omega)) u hu
    have hlt : ((k : ℕ∞ω)) < ((k : ℕ∞ω) + 1) := by
      rw [show (k : ℕ∞ω) + 1 = ((k + 1 : ℕ) : ℕ∞ω) by norm_cast]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have hder : HasDerivWithinAt (iteratedDerivWithin k Ξ (Set.Icc 0 h))
        (iteratedDerivWithin (k + 1) Ξ (Set.Icc 0 h) u) (Set.Icc 0 h) u := by
      rw [iteratedDerivWithin_succ (n := k)]
      exact (hΞ.differentiableOn_iteratedDerivWithin hlt
        (uniqueDiffOn_Icc hh) u hu).hasDerivWithinAt
    have hsum_fn : (fun s ↦ γ s + ∑ r ∈ Finset.range (k + 1),
          ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s) =
        fun s ↦ (γ s + ∑ r ∈ Finset.range k,
          ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s) +
          ((h - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
            iteratedDerivWithin k Ξ (Set.Icc 0 h) s := by
      ext s; rw [Finset.sum_range_succ, add_assoc]
    rw [hsum_fn]
    exact (ih.add ((hasDerivAt_sub_pow_div_factorial h k u).hasDerivWithinAt.smul
      hder)).congr_deriv (by rw [neg_smul]; abel)

private lemma norm_ode_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ Ξ : ℝ → E} {h M : ℝ} (p : ℕ)
    (hh : 0 < h) (hΞ : ContDiffOn ℝ p Ξ (Set.Icc 0 h))
    (hγ_ode : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt γ (Ξ u) (Set.Icc 0 h) u)
    (hM : ∀ u ∈ Set.Icc 0 h, ‖iteratedDerivWithin p Ξ (Set.Icc 0 h) u‖ ≤ M) :
    ‖γ h - (γ 0 + ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0)‖ ≤
      M / ((p + 1).factorial : ℝ) * h ^ (p + 1) := by
  let P : ℝ → E := fun s ↦ γ s + ∑ r ∈ Finset.range p,
    ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s
  have hP_bound := norm_le_of_hasDerivWithinAt_le (G := fun s ↦ P s - P 0) (B := M) (k := p) hh
    (sub_self _) (fun u hu ↦ (hasDerivWithinAt_ode_taylor hh hγ_ode p hΞ u hu).sub_const (P 0))
    fun u hu ↦ by
      have hc : 0 ≤ (h - u) ^ p / (p.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) p) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM u hu) hc
  have hPh : P h = γ h := by simp [P, sub_self]
  have hP0 : P 0 = γ 0 + ∑ r ∈ Finset.range p,
      (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0 := by
    simp [P]
  rwa [hPh, hP0] at hP_bound

/-- Within-domain local truncation error bound for an explicit Runge–Kutta step of order `p ≥ 1`
on a target invariant domain `s_t`. -/
theorem norm_explicitStep_local_error_within_le {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit)
    {p : ℕ} (hord : T.HasFaaButcherOrder p) (hp : 1 ≤ p)
    {G : E → E} {s_t : Set E} (hG : ContDiffOn ℝ p G s_t) (hs_t : UniqueDiffOn ℝ s_t)
    {γ : ℝ → E} {h M_num M_exact : ℝ} (hh : 0 < h)
    (hmaps_stage : ∀ i : Fin s, Set.MapsTo (fun u : ℝ ↦ T.explicitStages G u (γ 0) i)
      (Set.Icc 0 h) s_t)
    (hγ_maps : Set.MapsTo γ (Set.Icc 0 h) s_t)
    (hγ_cd : ContDiffOn ℝ p γ (Set.Icc 0 h))
    (hγ_ode : ∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt γ (G (γ τ)) (Set.Icc 0 h) τ)
    (hM_num : ∀ u ∈ Set.Icc 0 h,
      ‖iteratedDerivWithin p
        (fun u' ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u' (γ 0) i))
        (Set.Icc 0 h) u‖ ≤ M_num)
    (hM_exact : ∀ τ ∈ Set.Icc 0 h,
      ‖∑ t : ButcherTableau.FaaTree (p + 1), elemDiffWithin G s_t t (γ τ)‖ ≤ M_exact) :
    ‖T.explicitStep G h (γ 0) - γ h‖ ≤
      (M_num / (p.factorial : ℝ) + M_exact / ((p + 1).factorial : ℝ)) * h ^ (p + 1) := by
  have hs_u : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) h) := uniqueDiffOn_Icc hh
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) h := ⟨le_rfl, hh.le⟩
  have hstage_cd := contDiffOn_explicitStages_within T hG (γ 0) hmaps_stage
  let Ψ : ℝ → E := fun u ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u (γ 0) i)
  let Ξ : ℝ → E := G ∘ γ
  have hΨ_cd : ContDiffOn ℝ p Ψ (Set.Icc 0 h) := ContDiffOn.sum fun i _ ↦
    contDiffOn_const.smul (hG.comp (hstage_cd i) (hmaps_stage i))
  have hΞ_cd : ContDiffOn ℝ p Ξ (Set.Icc 0 h) := hG.comp hγ_cd hγ_maps
  have hnum := norm_within_taylor_remainder_le (Ψ := Ψ) hp hh hΨ_cd hM_num
  have hexact := norm_ode_taylor_remainder_le (γ := γ) (Ξ := Ξ) p hh hΞ_cd hγ_ode fun τ hτ ↦ by
    rw [iteratedDerivWithin_comp_eq_sum_elemDiffWithin hG hs_t hγ_cd hs_u hγ_maps hγ_ode
      le_rfl τ hτ]
    exact hM_exact τ hτ
  have hjet : (∑ r ∈ Finset.range p,
        (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) 0) =
      ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrp : r < p := Finset.mem_range.mp hr
    rw [iteratedDerivWithin_explicitIncrement_zero_of_hasFaaButcherOrder hT hord hG hs_t hh (γ 0)
        hmaps_stage hrp,
      iteratedDerivWithin_comp_eq_sum_elemDiffWithin hG hs_t hγ_cd hs_u hγ_maps hγ_ode
        hrp.le 0 h0_mem, smul_smul]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul]; ring
  have hsplit : T.explicitStep G h (γ 0) - γ h =
      (h • Ψ h - ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDerivWithin r Ψ (Set.Icc 0 h) 0) -
      (γ h - (γ 0 + ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0)) := by
    rw [T.explicitStep_eq_add_smul, hjet]; abel
  rw [hsplit]; exact ((norm_sub_le _ _).trans (add_le_add hnum hexact)).trans_eq (by ring)

end LocalizedButcher

end Papers.arxiv_2502_07040
