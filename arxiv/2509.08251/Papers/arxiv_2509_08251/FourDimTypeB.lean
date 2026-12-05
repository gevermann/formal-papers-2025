module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08251.HenonMaps
public import Papers.arxiv_2509_08251.TopologicalHorseshoe
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-Dimensional Coupled Hénon Map: Type-B Singly Folded Horseshoe

This module formalizes the Type-B anti-integrable regime of the four-dimensional coupled Hénon map
in the linear transformed coordinates $(X, Y, Z, W)$ (`henonMapIIITransformed`) from Jizhou Li,
Keisuke Fujioka, and Akira Shudo, *Paperfolding Structures as Templates for Horseshoes in
Multidimensional Hénon Maps* (`arXiv:2509.08251v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.typeBSetL`, `Papers.arxiv_2509_08251.typeBSetH`,
  `Papers.arxiv_2509_08251.typeBSetM`, `Papers.arxiv_2509_08251.typeBSetN`,
  `Papers.arxiv_2509_08251.henonMapIIITransformed_inter_eq_M_inter_N`: subspace section sets
  $L(X, Z; V)$, $H(Y, W; V)$, $M(V)$, $N(V)$ and the factorization $F(d(V)) \cap R_F = M(V) \cap
  N(V)$.
* `Papers.arxiv_2509_08251.typeBWMax`, `Papers.arxiv_2509_08251.typeBWMin`,
  `Papers.arxiv_2509_08251.typeBWStar`, `Papers.arxiv_2509_08251.typeBGammaW`,
  `Papers.arxiv_2509_08251.abs_typeBGammaW_le_typeBWStar`,
  `Papers.arxiv_2509_08251.typeBGammaW_mem_Icc_min_max`,
  `Papers.arxiv_2509_08251.isHorizontalSlice_typeBSetL`: linear $(Y, W)$-graph $\Gamma_W$,
  uniform $W^*$ bounds, and horizontal-slice structure of $L(X, Z; V)$.
* `Papers.arxiv_2509_08251.typeBGammaX`, `Papers.arxiv_2509_08251.typeBGammaXMin`,
  `Papers.arxiv_2509_08251.typeBGammaXMax`, `Papers.arxiv_2509_08251.typeBGammaXMin_vertex_gt`,
  `Papers.arxiv_2509_08251.typeBGammaXMax_endpoints_eq`,
  `Papers.arxiv_2509_08251.typeBSetH_eq_union_disjoint_slices`: parabolic $(X, Z)$-family
  $\Gamma_X$, bounding curves $\Gamma_X^{\min}$ and $\Gamma_X^{\max}$, vertex/corner properties,
  and two-slice decomposition of $H(Y, W; V)$ for $|W| \le W^*$.
* `Papers.arxiv_2509_08251.henonMapIIITransformed_typeB_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henonMapIIITransformed_typeB_semiconj_twoShift`,
  `Papers.arxiv_2509_08251.henonMapIII_typeB_semiconj_twoShift`,
  `Papers.arxiv_2509_08251.typeB_witness_24_2_10`: two-slice horseshoe crossing theorem and
  two-shift topological semi-conjugacies for $F$ and $f_{\mathrm{III}}$, plus concrete asymmetric
  witness $(A_0, A_1, c) = (24, 2, 10)$.

## Source correspondence

* Disk image and $M(V) \cap N(V)$ decomposition: `Paperfolding.tex:1140-1208`.
* Type-B parameter bounds and linear $(Y, W)$-slice $L(X, Z; V)$:
  `Paperfolding.tex:1209-1261`.
* Parabolic $(X, Z)$-slices $H(Y, W; V)$, Type-B two-slice horseshoe conclusion, and two-shift
  semi-conjugacy:
  `Paperfolding.tex:1262-1328`.

## Formalization notes

The main Type-B two-slice horseshoe and two-shift semi-conjugacy (`Paperfolding.tex:1325-1328`)
hold unconditionally under the stated parameter bounds (`\label{eq:typeB_sufficient1}`--
`\label{eq:typeB_sufficient3}`). Two intermediate display steps require mild domain guards
(`not_typeBWMin_le_typeBGammaW_of_neg_A₁` and `typeBSetH_empty_at_boundary_W`; see
`Papers/arxiv_2509_08251/README.md` `## Formalization Notes`):
`W^{\min} \le \Gamma_W` needs $-2R \le A_1$ (while
$|\Gamma_W| \le W^*$ holds for all $A_1$), and $H(Y, W; V)$ decomposes into two slices on the
effective strip $|W| \le W^*$ rather than all $|W| \le R$.
-/

public section

namespace Papers.arxiv_2509_08251

open Function Set

/-! ### Coordinate Helpers and Closed-Graph Continuity -/

private theorem mem_hypercube1_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 1)} :
    p ∈ hypercube 1 r ↔ |p 0| ≤ r := by
  rw [mem_hypercube_iff]
  exact ⟨fun h ↦ h 0, fun h0 i ↦ by fin_cases i; exact h0⟩

private theorem mem_hypercube2_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hypercube 2 r ↔ |p 0| ≤ r ∧ |p 1| ≤ r := by
  rw [mem_hypercube_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem continuous_of_isClosed_graph {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y]
    {ψ : X → Y} {G : Set (X × Y)}
    (hG_closed : IsClosed G) (hG_iff : ∀ x y, (x, y) ∈ G ↔ y = ψ x) :
    Continuous ψ := by
  rw [continuous_iff_isClosed]
  intro F hF
  have heq : ψ ⁻¹' F = Prod.fst '' (G ∩ Set.univ ×ˢ F) := by
    ext x
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and, Prod.exists]
    exact ⟨fun hx ↦ ⟨x, ψ x, ⟨(hG_iff x (ψ x)).mpr rfl, hx⟩, rfl⟩,
      fun ⟨x', y, ⟨hxy, hy⟩, hxx'⟩ ↦ hxx' ▸ (hG_iff x' y).mp hxy ▸ hy⟩
  rw [heq]
  exact ((hG_closed.inter (isClosed_univ.prod hF)).isCompact.image continuous_fst).isClosed

/-! ### Analytic Representation of $F(d(V))$ and Factorization $M(V) \cap N(V)$ -/

/-- Analytic characterization of $F(d(V))$ in Type-B horizontal/vertical coordinates
$((X, Y), (Z, W)) \in \mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem mem_henonMapIIITransformed_image_horizontalDisk_iff (A₀ A₁ c R : ℝ)
    (V : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ (split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm) ''
        horizontalDisk (hypercube 2 R) V ↔
      p.2 ∈ hypercube 2 R ∧
        A₀ - (p.2 0 ^ 2 + p.2 1 ^ 2) - p.1 0 = V 0 ∧
        A₁ - 2 * p.2 0 * p.2 1 - p.1 1 + 2 * c * p.2 1 = V 1 := by
  simp only [mem_image, comp_apply, mem_horizontalDisk_iff]
  constructor
  · rintro ⟨⟨q1, q2⟩, ⟨hq1, hq2⟩, hp⟩
    rw [split4_2_2_symm_apply] at hp
    dsimp only at hq1 hq2 hp
    rw [hq2, henonMapIIITransformed_apply, split4_2_2_apply] at hp
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, vec2_eta] at hp
    have hp1 : p.1 = vec2 (A₀ - (q1 0 ^ 2 + q1 1 ^ 2) - V 0)
        (A₁ - 2 * q1 0 * q1 1 - V 1 + 2 * c * q1 1) := (congr_arg Prod.fst hp).symm
    have hp2 : p.2 = q1 := (congr_arg Prod.snd hp).symm
    have hX : p.1 0 = A₀ - (q1 0 ^ 2 + q1 1 ^ 2) - V 0 := by
      simpa using congr_arg (· 0) hp1
    have hY : p.1 1 = A₁ - 2 * q1 0 * q1 1 - V 1 + 2 * c * q1 1 := by
      simpa using congr_arg (· 1) hp1
    rw [hp2]
    exact ⟨hq1, by linarith, by linarith⟩
  · rintro ⟨hp2, eq0, eq1⟩
    refine ⟨(p.2, V), ⟨hp2, rfl⟩, ?_⟩
    rw [split4_2_2_symm_apply, henonMapIIITransformed_apply, split4_2_2_apply]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, vec2_eta]
    refine Prod.ext (ext_fin2 ?_ ?_) rfl
    · simp only [vec2_zero]; linarith
    · simp only [vec2_one]; linarith

/-- Analytic characterization of $F(d(V)) \cap R_F$ inside $R_F = [-R, R]^2 \times [-R, R]^2$. -/
theorem mem_henonMapIIITransformed_inter_hypercylinder_iff (A₀ A₁ c R : ℝ)
    (V : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ (split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm) ''
        horizontalDisk (hypercube 2 R) V ∩
        hypercylinder (hypercube 2 R) (hypercube 2 R) ↔
      p.1 ∈ hypercube 2 R ∧ p.2 ∈ hypercube 2 R ∧
        A₀ - (p.2 0 ^ 2 + p.2 1 ^ 2) - p.1 0 = V 0 ∧
        A₁ - 2 * p.2 0 * p.2 1 - p.1 1 + 2 * c * p.2 1 = V 1 := by
  rw [mem_inter_iff, mem_henonMapIIITransformed_image_horizontalDisk_iff, mem_hypercylinder_iff]
  tauto

/-- Planar section $L(X, Z; V) = \{(Y, W) \in [-R, R]^2 \mid A_1 - 2 Z W - Y + 2 c W = W_V\}$ in
the $(Y, W)$-subspace for $(X, Z) \in \mathbb{R}^2$ and $V = (Z_V, W_V) \in \mathbb{R}^2$. -/
def typeBSetL (A₁ c R : ℝ) (XZ V : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {yw ∈ hypercube 2 R | A₁ - 2 * XZ 1 * yw 1 - yw 0 + 2 * c * yw 1 = V 1}

theorem typeBSetL_def (A₁ c R : ℝ) (XZ V : EuclideanSpace ℝ (Fin 2)) :
    typeBSetL A₁ c R XZ V =
      {yw ∈ hypercube 2 R | A₁ - 2 * XZ 1 * yw 1 - yw 0 + 2 * c * yw 1 = V 1} := by rfl

@[simp, grind =]
theorem mem_typeBSetL_iff {A₁ c R : ℝ} {XZ V yw : EuclideanSpace ℝ (Fin 2)} :
    yw ∈ typeBSetL A₁ c R XZ V ↔
      yw ∈ hypercube 2 R ∧ A₁ - 2 * XZ 1 * yw 1 - yw 0 + 2 * c * yw 1 = V 1 := by rfl

/-- Planar section $H(Y, W; V) = \{(X, Z) \in [-R, R]^2 \mid A_0 - (Z^2 + W^2) - X = Z_V\}$ in
the $(X, Z)$-subspace for $(Y, W) \in \mathbb{R}^2$ and $V = (Z_V, W_V) \in \mathbb{R}^2$. -/
def typeBSetH (A₀ R : ℝ) (YW V : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {xz ∈ hypercube 2 R | A₀ - (xz 1 ^ 2 + YW 1 ^ 2) - xz 0 = V 0}

theorem typeBSetH_def (A₀ R : ℝ) (YW V : EuclideanSpace ℝ (Fin 2)) :
    typeBSetH A₀ R YW V =
      {xz ∈ hypercube 2 R | A₀ - (xz 1 ^ 2 + YW 1 ^ 2) - xz 0 = V 0} := by rfl

@[simp, grind =]
theorem mem_typeBSetH_iff {A₀ R : ℝ} {YW V xz : EuclideanSpace ℝ (Fin 2)} :
    xz ∈ typeBSetH A₀ R YW V ↔
      xz ∈ hypercube 2 R ∧ A₀ - (xz 1 ^ 2 + YW 1 ^ 2) - xz 0 = V 0 := by rfl

/-- Four-dimensional constraint set $M(V)$ fibered over $(X, Z) \in [-R, R]^2$ with fibers
$L(X, Z; V)$. -/
def typeBSetM (A₁ c R : ℝ) (V : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | vec2 (p.1 0) (p.2 0) ∈ hypercube 2 R ∧
    vec2 (p.1 1) (p.2 1) ∈ typeBSetL A₁ c R (vec2 (p.1 0) (p.2 0)) V}

theorem typeBSetM_def (A₁ c R : ℝ) (V : EuclideanSpace ℝ (Fin 2)) :
    typeBSetM A₁ c R V =
      {p | vec2 (p.1 0) (p.2 0) ∈ hypercube 2 R ∧
        vec2 (p.1 1) (p.2 1) ∈ typeBSetL A₁ c R (vec2 (p.1 0) (p.2 0)) V} := by rfl

/-- Four-dimensional constraint set $N(V)$ fibered over $(Y, W) \in [-R, R]^2$ with fibers
$H(Y, W; V)$. -/
def typeBSetN (A₀ R : ℝ) (V : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | vec2 (p.1 1) (p.2 1) ∈ hypercube 2 R ∧
    vec2 (p.1 0) (p.2 0) ∈ typeBSetH A₀ R (vec2 (p.1 1) (p.2 1)) V}

theorem typeBSetN_def (A₀ R : ℝ) (V : EuclideanSpace ℝ (Fin 2)) :
    typeBSetN A₀ R V =
      {p | vec2 (p.1 1) (p.2 1) ∈ hypercube 2 R ∧
        vec2 (p.1 0) (p.2 0) ∈ typeBSetH A₀ R (vec2 (p.1 1) (p.2 1)) V} := by rfl

/-- Exact decomposition $F(d(V)) \cap R_F = M(V) \cap N(V)$ decoupling the $(Y, W)$- and
$(X, Z)$-constraints. -/
theorem henonMapIIITransformed_inter_eq_M_inter_N (A₀ A₁ c R : ℝ)
    (V : EuclideanSpace ℝ (Fin 2)) :
    (split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm) ''
        horizontalDisk (hypercube 2 R) V ∩
        hypercylinder (hypercube 2 R) (hypercube 2 R) =
      typeBSetM A₁ c R V ∩ typeBSetN A₀ R V := by
  ext ⟨u, s⟩
  rw [mem_henonMapIIITransformed_inter_hypercylinder_iff, mem_inter_iff,
    typeBSetM_def, typeBSetN_def]
  simp only [mem_ofPred_eq, mem_typeBSetL_iff, mem_typeBSetH_iff, mem_hypercube2_iff,
    vec2_zero, vec2_one]
  tauto

/-! ### Extremal Quantities $W^{\max}$, $W^{\min}$, $W^*$ and Linear Slice $L(X, Z; V)$ -/

/-- Upper extremal quantity $W^{\max} = (2 R - A_1) / (2 (c - R))$ for $\Gamma_W$. -/
noncomputable def typeBWMax (A₁ c R : ℝ) : ℝ :=
  (2 * R - A₁) / (2 * (c - R))

theorem typeBWMax_def (A₁ c R : ℝ) :
    typeBWMax A₁ c R = (2 * R - A₁) / (2 * (c - R)) := by rfl

/-- Lower extremal quantity $W^{\min} = (-2 R - A_1) / (2 (c - R))$ for $\Gamma_W$. -/
noncomputable def typeBWMin (A₁ c R : ℝ) : ℝ :=
  (-2 * R - A₁) / (2 * (c - R))

theorem typeBWMin_def (A₁ c R : ℝ) :
    typeBWMin A₁ c R = (-2 * R - A₁) / (2 * (c - R)) := by rfl

/-- Symmetric uniform bound $W^* = \max(|W^{\max}|, |W^{\min}|)$ on $|W|$ across $L(X, Z; V)$. -/
noncomputable def typeBWStar (A₁ c R : ℝ) : ℝ :=
  max |typeBWMax A₁ c R| |typeBWMin A₁ c R|

theorem typeBWStar_def (A₁ c R : ℝ) :
    typeBWStar A₁ c R = max |typeBWMax A₁ c R| |typeBWMin A₁ c R| := by rfl

/-- Nonnegativity of `typeBWStar A₁ c R`. -/
theorem typeBWStar_nonneg (A₁ c R : ℝ) : 0 ≤ typeBWStar A₁ c R := by
  rw [typeBWStar_def]
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Linear graph function $\Gamma_W(Y; Z, s) = (Y - A_1 - s) / (2 (c - Z))$ parameterizing
$L(X, Z; V)$ at $s = -W_V$. -/
noncomputable def typeBGammaW (A₁ c Y Z s : ℝ) : ℝ :=
  (Y - A₁ - s) / (2 * (c - Z))

theorem typeBGammaW_def (A₁ c Y Z s : ℝ) :
    typeBGammaW A₁ c Y Z s = (Y - A₁ - s) / (2 * (c - Z)) := by rfl

/-- Equivalence between the $(Y, W)$-constraint in $L(X, Z; V)$ and $W = \Gamma_W(Y; Z, -W_V)$
when $Z < c$. -/
theorem eq_typeBGammaW_iff {A₁ c Y Z W W_V : ℝ} (hZc : Z < c) :
    A₁ - 2 * Z * W - Y + 2 * c * W = W_V ↔ W = typeBGammaW A₁ c Y Z (-W_V) := by
  have hden : 2 * (c - Z) ≠ 0 := by linarith
  rw [typeBGammaW_def]
  field_simp [hden]
  constructor <;> intro h <;> linarith

/-- Evaluation $\Gamma_W(R; R, -R) = W^{\max}$. -/
theorem typeBGammaW_eval_max (A₁ c R : ℝ) :
    typeBGammaW A₁ c R R (-R) = typeBWMax A₁ c R := by
  rw [typeBGammaW_def, typeBWMax_def]
  ring

/-- Evaluation $\Gamma_W(-R; R, R) = W^{\min}$. -/
theorem typeBGammaW_eval_min (A₁ c R : ℝ) :
    typeBGammaW A₁ c (-R) R R = typeBWMin A₁ c R := by
  rw [typeBGammaW_def, typeBWMin_def]
  ring

/-- Upper bound $\Gamma_W(Y; Z, s) \le W^{\max}$ for $A_1 \le R$, $0 \le R < c$, and
$|Y|, |Z|, |s| \le R$. -/
theorem typeBGammaW_le_typeBWMax {A₁ c R Y Z s : ℝ}
    (hA₁ : A₁ ≤ R) (hR : 0 ≤ R) (hRc : R < c)
    (hY : |Y| ≤ R) (hZ : |Z| ≤ R) (hs : |s| ≤ R) :
    typeBGammaW A₁ c Y Z s ≤ typeBWMax A₁ c R := by
  obtain ⟨_, hY_hi⟩ := abs_le.mp hY
  obtain ⟨_, hZ_hi⟩ := abs_le.mp hZ
  obtain ⟨hs_lo, _⟩ := abs_le.mp hs
  have hdenZ : 0 < 2 * (c - Z) := by linarith
  have hdenR : 0 < 2 * (c - R) := by linarith
  rw [typeBGammaW_def, typeBWMax_def]
  calc (Y - A₁ - s) / (2 * (c - Z))
      ≤ (2 * R - A₁) / (2 * (c - Z)) :=
        div_le_div_of_nonneg_right (by linarith) hdenZ.le
    _ ≤ (2 * R - A₁) / (2 * (c - R)) :=
        div_le_div_of_nonneg_left (by linarith) hdenR (by linarith)

/-- Signed lower bound $W^{\min} \le \Gamma_W(Y; Z, s)$ when $-2 R \le A_1$, $R < c$, and
$|Y|, |Z|, |s| \le R$. -/
theorem typeBWMin_le_typeBGammaW {A₁ c R Y Z s : ℝ}
    (hA₁_lo : -2 * R ≤ A₁) (hRc : R < c)
    (hY : |Y| ≤ R) (hZ : |Z| ≤ R) (hs : |s| ≤ R) :
    typeBWMin A₁ c R ≤ typeBGammaW A₁ c Y Z s := by
  obtain ⟨hY_lo, _⟩ := abs_le.mp hY
  obtain ⟨_, hZ_hi⟩ := abs_le.mp hZ
  obtain ⟨_, hs_hi⟩ := abs_le.mp hs
  have hdenZ : 0 < 2 * (c - Z) := by linarith
  have hdenR : 0 < 2 * (c - R) := by linarith
  rw [typeBWMin_def, typeBGammaW_def, div_le_div_iff₀ hdenR hdenZ]
  nlinarith

/-- Two-sided extremal interval bound $W^{\min} \le \Gamma_W(Y; Z, s) \le W^{\max}$ when
$-2 R \le A_1$, $A_1 \le R$, $0 \le R < c$, and $|Y|, |Z|, |s| \le R$. -/
theorem typeBGammaW_mem_Icc_min_max {A₁ c R Y Z s : ℝ}
    (hA₁_lo : -2 * R ≤ A₁) (hA₁_hi : A₁ ≤ R) (hR : 0 ≤ R) (hRc : R < c)
    (hY : |Y| ≤ R) (hZ : |Z| ≤ R) (hs : |s| ≤ R) :
    typeBWMin A₁ c R ≤ typeBGammaW A₁ c Y Z s ∧
      typeBGammaW A₁ c Y Z s ≤ typeBWMax A₁ c R :=
  ⟨typeBWMin_le_typeBGammaW hA₁_lo hRc hY hZ hs,
    typeBGammaW_le_typeBWMax hA₁_hi hR hRc hY hZ hs⟩

/-- Unconditional uniform magnitude bound $|\Gamma_W(Y; Z, s)| \le W^*$ for $R < c$ and
$|Y|, |Z|, |s| \le R$. -/
theorem abs_typeBGammaW_le_typeBWStar {A₁ c R Y Z s : ℝ}
    (hRc : R < c) (hY : |Y| ≤ R) (hZ : |Z| ≤ R) (hs : |s| ≤ R) :
    |typeBGammaW A₁ c Y Z s| ≤ typeBWStar A₁ c R := by
  obtain ⟨hY_lo, hY_hi⟩ := abs_le.mp hY
  obtain ⟨_, hZ_hi⟩ := abs_le.mp hZ
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hs
  have hdenZ : 0 < 2 * (c - Z) := by linarith
  have hdenR : 0 < 2 * (c - R) := by linarith
  have hnum_abs : |Y - A₁ - s| ≤ max |2 * R - A₁| |-2 * R - A₁| := by
    rcases le_or_gt 0 (Y - A₁ - s) with hnn | hneg
    · calc |Y - A₁ - s| = Y - A₁ - s := abs_of_nonneg hnn
        _ ≤ 2 * R - A₁ := by linarith
        _ ≤ |2 * R - A₁| := le_abs_self _
        _ ≤ max |2 * R - A₁| |-2 * R - A₁| := le_max_left _ _
    · calc |Y - A₁ - s| = -(Y - A₁ - s) := abs_of_neg hneg
        _ ≤ -(-2 * R - A₁) := by linarith
        _ ≤ |-2 * R - A₁| := neg_le_abs _
        _ ≤ max |2 * R - A₁| |-2 * R - A₁| := le_max_right _ _
  rw [typeBGammaW_def, abs_div, abs_of_pos hdenZ, typeBWStar_def, typeBWMax_def, typeBWMin_def,
    abs_div, abs_div, abs_of_pos hdenR]
  calc |Y - A₁ - s| / (2 * (c - Z))
      ≤ |Y - A₁ - s| / (2 * (c - R)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hdenR (by linarith)
    _ ≤ max |2 * R - A₁| |-2 * R - A₁| / (2 * (c - R)) :=
        div_le_div_of_nonneg_right hnum_abs hdenR.le
    _ = max (|2 * R - A₁| / (2 * (c - R))) (|-2 * R - A₁| / (2 * (c - R))) := by
        rcases le_total |2 * R - A₁| |-2 * R - A₁| with hle | hle
        · rw [max_eq_right hle,
            max_eq_right (div_le_div_of_nonneg_right hle hdenR.le)]
        · rw [max_eq_left hle,
            max_eq_left (div_le_div_of_nonneg_right hle hdenR.le)]

/-- Square-inclusion bound $-R \le \Gamma_W(Y; Z, s) \le R$ whenever $R < c$, $W^* \le R$, and
$|Y|, |Z|, |s| \le R$. -/
theorem typeBGammaW_bounds_of_typeBWStar_le {A₁ c R Y Z s : ℝ}
    (hRc : R < c) (hW : typeBWStar A₁ c R ≤ R)
    (hY : |Y| ≤ R) (hZ : |Z| ≤ R) (hs : |s| ≤ R) :
    -R ≤ typeBGammaW A₁ c Y Z s ∧ typeBGammaW A₁ c Y Z s ≤ R :=
  abs_le.mp ((abs_typeBGammaW_le_typeBWStar hRc hY hZ hs).trans hW)

/-- For $R < c$, $W^* \le R$, $(X, Z) \in [-R, R]^2$, and $V \in [-R, R]^2$, the planar section
$L(X, Z; V)$ is a horizontal slice of $[-R, R] \times [-R, R]$. -/
theorem isHorizontalSlice_typeBSetL {A₁ c R : ℝ} {XZ V : EuclideanSpace ℝ (Fin 2)}
    (hRc : R < c) (hW : typeBWStar A₁ c R ≤ R)
    (hXZ : XZ ∈ hypercube 2 R) (hV : V ∈ hypercube 2 R) :
    IsHorizontalSlice (hypercube 1 R) (hypercube 1 R) (split2_1_1 '' typeBSetL A₁ c R XZ V) := by
  have hZ_abs : |XZ 1| ≤ R := (mem_hypercube2_iff.mp hXZ).2
  have hZc : XZ 1 < c := (le_of_abs_le hZ_abs).trans_lt hRc
  have hs_abs : |-V 1| ≤ R := by simpa using (mem_hypercube2_iff.mp hV).2
  have heq : split2_1_1 '' typeBSetL A₁ c R XZ V =
      horizontalSliceGraph (hypercube 1 R)
        (fun u ↦ vec1 (typeBGammaW A₁ c (u 0) (XZ 1) (-V 1))) := by
    ext ⟨u, w⟩
    simp only [mem_image, mem_typeBSetL_iff, mem_hypercube2_iff, eq_typeBGammaW_iff hZc,
      mem_horizontalSliceGraph_iff, mem_hypercube1_iff]
    constructor
    · rintro ⟨yw, ⟨⟨hy, _⟩, hgw⟩, hsplit⟩
      have hu : u = vec1 (yw 0) := by simpa using (congr_arg Prod.fst hsplit).symm
      have hw : w = vec1 (yw 1) := by simpa using (congr_arg Prod.snd hsplit).symm
      rw [hu, hw]
      simp [hy, hgw]
    · rintro ⟨hu, rfl⟩
      have hbounds := typeBGammaW_bounds_of_typeBWStar_le hRc hW hu hZ_abs hs_abs
      refine ⟨vec2 (u 0) (typeBGammaW A₁ c (u 0) (XZ 1) (-V 1)), ?_, ?_⟩
      · simp [hu, abs_le.mpr hbounds]
      · simp
  rw [heq]
  refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
  · have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 1) ↦
        typeBGammaW A₁ c (u 0) (XZ 1) (-V 1) := by
      have heq_fn : (fun u : EuclideanSpace ℝ (Fin 1) ↦
          typeBGammaW A₁ c (u 0) (XZ 1) (-V 1)) =
          fun u ↦ (u 0 - A₁ - -V 1) / (2 * (c - XZ 1)) := by
        ext u; rw [typeBGammaW_def]
      rw [heq_fn]
      exact (((continuous_coord (d := 1) 0).sub continuous_const).sub continuous_const).div_const _
    exact (continuous_vec1 hcont).continuousOn
  · intro u hu
    rw [mem_hypercube1_iff, vec1_zero]
    exact abs_le.mpr
      (typeBGammaW_bounds_of_typeBWStar_le hRc hW (mem_hypercube1_iff.mp hu) hZ_abs hs_abs)

/-! ### Parabolic Family $\Gamma_X$, Bounding Curves, and Two-Slice Decomposition of $H(Y, W; V)$ -/

/-- Parabolic graph function $\Gamma_X(Z; W, Z_V) = -Z^2 - W^2 + A_0 - Z_V$ parameterizing
$H(Y, W; V)$ in the $(X, Z)$-plane. -/
def typeBGammaX (A₀ W Z_V Z : ℝ) : ℝ :=
  -Z ^ 2 - W ^ 2 + A₀ - Z_V

theorem typeBGammaX_def (A₀ W Z_V Z : ℝ) :
    typeBGammaX A₀ W Z_V Z = -Z ^ 2 - W ^ 2 + A₀ - Z_V := by rfl

/-- Leftmost bounding parabola $\Gamma_X^{\min}(Z) = -Z^2 - (W^*)^2 + A_0 - R$. -/
noncomputable def typeBGammaXMin (A₀ A₁ c R Z : ℝ) : ℝ :=
  -Z ^ 2 - typeBWStar A₁ c R ^ 2 + A₀ - R

theorem typeBGammaXMin_def (A₀ A₁ c R Z : ℝ) :
    typeBGammaXMin A₀ A₁ c R Z = -Z ^ 2 - typeBWStar A₁ c R ^ 2 + A₀ - R := by rfl

/-- Evaluation identity $\Gamma_X^{\min}(Z) = \Gamma_X(Z; W^*, R)$. -/
theorem typeBGammaXMin_eq_eval (A₀ A₁ c R Z : ℝ) :
    typeBGammaXMin A₀ A₁ c R Z = typeBGammaX A₀ (typeBWStar A₁ c R) R Z := by
  rw [typeBGammaXMin_def, typeBGammaX_def]

/-- Rightmost bounding parabola $\Gamma_X^{\max}(Z) = -Z^2 + A_0 + R$. -/
def typeBGammaXMax (A₀ R Z : ℝ) : ℝ :=
  -Z ^ 2 + A₀ + R

theorem typeBGammaXMax_def (A₀ R Z : ℝ) :
    typeBGammaXMax A₀ R Z = -Z ^ 2 + A₀ + R := by rfl

/-- Evaluation identity $\Gamma_X^{\max}(Z) = \Gamma_X(Z; 0, -R)$. -/
theorem typeBGammaXMax_eq_eval (A₀ R Z : ℝ) :
    typeBGammaXMax A₀ R Z = typeBGammaX A₀ 0 (-R) Z := by
  rw [typeBGammaXMax_def, typeBGammaX_def]
  ring

private theorem two_lt_of_devaneyRadius_lt_sub {A₀ w : ℝ}
    (h : devaneyRadius A₀ < A₀ - w ^ 2 - devaneyRadius A₀) : 2 < A₀ := by
  have h1 : 1 ≤ devaneyRadius A₀ := by
    rw [devaneyRadius_def]
    linarith [Real.sqrt_nonneg (1 + A₀)]
  nlinarith

/-- Vertex overshooting property for $\Gamma_X^{\min}$: at $Z = 0$, the vertex $X$-coordinate
$A_0 - (W^*)^2 - R$ strictly exceeds $R$. -/
theorem typeBGammaXMin_vertex_gt {A₀ A₁ c R : ℝ}
    (hX : R < A₀ - typeBWStar A₁ c R ^ 2 - R) :
    R < typeBGammaXMin A₀ A₁ c R 0 := by
  rw [typeBGammaXMin_def]
  linarith

/-- Corner intersection property for $\Gamma_X^{\max}$: for $R = 1 + \sqrt{1 + A_0}$ with
$-1 \le A_0$, $\Gamma_X^{\max}(\pm R) = -R$. -/
theorem typeBGammaXMax_endpoints_eq {A₀ : ℝ} (hA₀ : -1 ≤ A₀) :
    typeBGammaXMax A₀ (devaneyRadius A₀) (devaneyRadius A₀) = -devaneyRadius A₀ ∧
      typeBGammaXMax A₀ (devaneyRadius A₀) (-devaneyRadius A₀) = -devaneyRadius A₀ := by
  have hsq := devaneyRadius_sq hA₀
  rw [typeBGammaXMax_def, typeBGammaXMax_def]
  exact ⟨by linarith, by nlinarith⟩

/-- Parabolic sandwich inequality $\Gamma_X^{\min}(Z) \le \Gamma_X(Z; W, Z_V) \le
\Gamma_X^{\max}(Z)$ for $|W| \le W^*$ and $|Z_V| \le R$. -/
theorem typeBGammaX_mem_Icc_min_max {A₀ A₁ c R W Z_V Z : ℝ}
    (hW : |W| ≤ typeBWStar A₁ c R) (hZV : |Z_V| ≤ R) :
    typeBGammaXMin A₀ A₁ c R Z ≤ typeBGammaX A₀ W Z_V Z ∧
      typeBGammaX A₀ W Z_V Z ≤ typeBGammaXMax A₀ R Z := by
  obtain ⟨hZV_lo, hZV_hi⟩ := abs_le.mp hZV
  have hW_sq : W ^ 2 ≤ typeBWStar A₁ c R ^ 2 := by
    have habs : |typeBWStar A₁ c R| = typeBWStar A₁ c R :=
      abs_of_nonneg (typeBWStar_nonneg A₁ c R)
    exact sq_le_sq.mpr (habs.symm ▸ hW)
  rw [typeBGammaXMin_def, typeBGammaX_def, typeBGammaXMax_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For $R = 1 + \sqrt{1 + A_0}$ satisfying $R < A_0 - (W^*)^2 - R$, $V \in [-R, R]^2$, and
$|W| \le W^*$, the planar section $H(Y, W; V)$ decomposes into two disjoint horizontal slices of
$[-R, R] \times [-R, R]$. -/
theorem typeBSetH_eq_union_disjoint_slices {A₀ A₁ c : ℝ} {YW V : EuclideanSpace ℝ (Fin 2)}
    (hX : devaneyRadius A₀ < A₀ - typeBWStar A₁ c (devaneyRadius A₀) ^ 2 - devaneyRadius A₀)
    (hV : V ∈ hypercube 2 (devaneyRadius A₀))
    (hW : |YW 1| ≤ typeBWStar A₁ c (devaneyRadius A₀)) :
    ∃ h₁ h₂ : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      IsHorizontalSlice (hypercube 1 (devaneyRadius A₀)) (hypercube 1 (devaneyRadius A₀)) h₁ ∧
      IsHorizontalSlice (hypercube 1 (devaneyRadius A₀)) (hypercube 1 (devaneyRadius A₀)) h₂ ∧
      Disjoint h₁ h₂ ∧
      split2_1_1 '' typeBSetH A₀ (devaneyRadius A₀) YW V = h₁ ∪ h₂ := by
  set R := devaneyRadius A₀
  have hA₀ : -1 ≤ A₀ := by linarith [two_lt_of_devaneyRadius_lt_sub hX]
  have hR_pos : 0 < R := devaneyRadius_pos A₀
  have hR_sq : R ^ 2 = A₀ + 2 * R := devaneyRadius_sq hA₀
  obtain ⟨hZV_lo, hZV_hi⟩ := abs_le.mp (mem_hypercube2_iff.mp hV).1
  have hW_sq : YW 1 ^ 2 ≤ typeBWStar A₁ c R ^ 2 := by
    have habs : |typeBWStar A₁ c R| = typeBWStar A₁ c R :=
      abs_of_nonneg (typeBWStar_nonneg A₁ c R)
    exact sq_le_sq.mpr (habs.symm ▸ hW)
  let ψPos : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun u ↦ vec1 (Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0))
  let ψNeg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun u ↦ vec1 (-Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0))
  have hrad_bounds : ∀ x : ℝ, |x| ≤ R →
      0 < A₀ - YW 1 ^ 2 - V 0 - x ∧ A₀ - YW 1 ^ 2 - V 0 - x ≤ R ^ 2 := by
    intro x hx
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
    exact ⟨by linarith, by nlinarith⟩
  have hcont_pos : Continuous ψPos :=
    continuous_vec1
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_coord (d := 1) 0)))
  have hcont_neg : Continuous ψNeg :=
    continuous_vec1
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_coord (d := 1) 0))).neg
  have hmaps_pos : MapsTo ψPos (hypercube 1 R) (hypercube 1 R) := by
    intro u hu
    rw [mem_hypercube1_iff] at hu ⊢
    simp only [ψPos, vec1_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (hrad_bounds (u 0) hu).2).trans (by rw [Real.sqrt_sq hR_pos.le])
  have hmaps_neg : MapsTo ψNeg (hypercube 1 R) (hypercube 1 R) := by
    intro u hu
    rw [mem_hypercube1_iff] at hu ⊢
    simp only [ψNeg, vec1_zero, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (hrad_bounds (u 0) hu).2).trans (by rw [Real.sqrt_sq hR_pos.le])
  refine ⟨horizontalSliceGraph (hypercube 1 R) ψPos,
    horizontalSliceGraph (hypercube 1 R) ψNeg,
    isHorizontalSlice_horizontalSliceGraph hcont_pos.continuousOn hmaps_pos,
    isHorizontalSlice_horizontalSliceGraph hcont_neg.continuousOn hmaps_neg, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro ⟨u, z⟩ hmem1 hmem2
    rw [mem_horizontalSliceGraph_iff] at hmem1 hmem2
    obtain ⟨hu, hz1⟩ := hmem1
    obtain ⟨_, hz2⟩ := hmem2
    have hpos : 0 < Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0) :=
      Real.sqrt_pos.mpr (hrad_bounds (u 0) (mem_hypercube1_iff.mp hu)).1
    have heq := congr_arg (· 0) (hz1.symm.trans hz2)
    simp only [ψPos, ψNeg, vec1_zero] at heq
    linarith
  · ext ⟨u, z⟩
    simp only [mem_image, mem_typeBSetH_iff, mem_hypercube2_iff, mem_union,
      mem_horizontalSliceGraph_iff, mem_hypercube1_iff, ψPos, ψNeg]
    constructor
    · rintro ⟨xz, ⟨⟨hx, _⟩, hxz⟩, hsplit⟩
      have hu : u = vec1 (xz 0) := by simpa using (congr_arg Prod.fst hsplit).symm
      have hz : z = vec1 (xz 1) := by simpa using (congr_arg Prod.snd hsplit).symm
      obtain ⟨hrad_pos, _⟩ := hrad_bounds (xz 0) hx
      have hsq : xz 1 ^ 2 = Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - xz 0) ^ 2 := by
        rw [Real.sq_sqrt hrad_pos.le]; linarith
      rw [hu, hz]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
      · exact Or.inl ⟨by simpa using hx, ext_fin1 (by simp [h1])⟩
      · exact Or.inr ⟨by simpa using hx, ext_fin1 (by simp [h1])⟩
    · rintro (⟨hu, rfl⟩ | ⟨hu, rfl⟩)
      · obtain ⟨hrad_pos, hrad_hi⟩ := hrad_bounds (u 0) hu
        have hsqrt_le : Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0) ≤ R :=
          (Real.sqrt_le_sqrt hrad_hi).trans (by rw [Real.sqrt_sq hR_pos.le])
        refine ⟨vec2 (u 0) (Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simpa using hu
        · simp [abs_of_nonneg (Real.sqrt_nonneg _), hsqrt_le]
        · simp only [vec2_zero, vec2_one, Real.sq_sqrt hrad_pos.le]; ring
        · simp
      · obtain ⟨hrad_pos, hrad_hi⟩ := hrad_bounds (u 0) hu
        have hsqrt_le : Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0) ≤ R :=
          (Real.sqrt_le_sqrt hrad_hi).trans (by rw [Real.sqrt_sq hR_pos.le])
        refine ⟨vec2 (u 0) (-Real.sqrt (A₀ - YW 1 ^ 2 - V 0 - u 0)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simpa using hu
        · simp [abs_of_nonneg (Real.sqrt_nonneg _), hsqrt_le]
        · simp only [vec2_zero, vec2_one, even_two.neg_pow, Real.sq_sqrt hrad_pos.le]; ring
        · simp

/-! ### Type-B Two-Slice Horseshoe Crossing Theorem -/

private theorem strictConvex_typeBG {c K z₁ z₂ a b : ℝ}
    (hz₁ : z₁ < c) (hz₂ : z₂ < c) (hne : z₁ ≠ z₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * z₁ + b * z₂) ^ 2 + K ^ 2 / (c - (a * z₁ + b * z₂)) ^ 2 <
      a * (z₁ ^ 2 + K ^ 2 / (c - z₁) ^ 2) +
        b * (z₂ ^ 2 + K ^ 2 / (c - z₂) ^ 2) := by
  have hsq_strict : (a * z₁ + b * z₂) ^ 2 < a * z₁ ^ 2 + b * z₂ ^ 2 := by
    have hdiff : a * z₁ ^ 2 + b * z₂ ^ 2 - (a * z₁ + b * z₂) ^ 2 =
        a * b * (z₁ - z₂) ^ 2 := by
      linear_combination -(a * z₁ ^ 2 + b * z₂ ^ 2) * hab
    have hpos : 0 < a * b * (z₁ - z₂) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  set u := c - z₁
  set v := c - z₂
  have hu : 0 < u := sub_pos.mpr hz₁
  have hv : 0 < v := sub_pos.mpr hz₂
  have huv_eq : c - (a * z₁ + b * z₂) = a * u + b * v := by
    dsimp [u, v]; linear_combination c * hab.symm
  have huv_pos : 0 < a * u + b * v := by positivity
  have h_inv_le : 1 / (a * u + b * v) ≤ a / u + b / v := by
    rw [div_le_iff₀ huv_pos]
    have hid : (a / u + b / v) * (a * u + b * v) - (a + b) ^ 2 =
        a * b * (u - v) ^ 2 / (u * v) := by
      field_simp [hu.ne', hv.ne']
      ring
    have hnn : 0 ≤ a * b * (u - v) ^ 2 / (u * v) := by positivity
    rw [hab, one_pow] at hid
    linarith
  have h_inv_sq_le : (1 / (a * u + b * v)) ^ 2 ≤ (a / u + b / v) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_inv_le 2
  have h_cs : (a / u + b / v) ^ 2 ≤ a / u ^ 2 + b / v ^ 2 := by
    have hid : (a + b) * (a / u ^ 2 + b / v ^ 2) - (a / u + b / v) ^ 2 =
        a * b * (1 / u - 1 / v) ^ 2 := by
      field_simp [hu.ne', hv.ne']
      ring
    have hnn : 0 ≤ a * b * (1 / u - 1 / v) ^ 2 := by positivity
    rw [hab, one_mul] at hid
    linarith
  have h_frac_le : K ^ 2 / (c - (a * z₁ + b * z₂)) ^ 2 ≤
      a * (K ^ 2 / u ^ 2) + b * (K ^ 2 / v ^ 2) := by
    rw [huv_eq]
    have h1 : 1 / (a * u + b * v) ^ 2 ≤ a / u ^ 2 + b / v ^ 2 := by
      simpa [one_pow, div_pow] using h_inv_sq_le.trans h_cs
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg K)
    calc K ^ 2 / (a * u + b * v) ^ 2
        = K ^ 2 * (1 / (a * u + b * v) ^ 2) := by ring
      _ ≤ K ^ 2 * (a / u ^ 2 + b / v ^ 2) := h2
      _ = a * (K ^ 2 / u ^ 2) + b * (K ^ 2 / v ^ 2) := by ring
  linarith

/-- Type-B two-slice horseshoe theorem: for $R = 1 + \sqrt{1 + A_0}$ satisfying $A_1 \le R < c$,
$R < A_0 - (W^*)^2 - R$, and $W^* \le R$, the transformed map $F$ carries every horizontal disk of
$R_F = [-R, R]^2 \times [-R, R]^2$ across two disjoint horizontal slices of $R_F$. -/
theorem henonMapIIITransformed_typeB_hasDisjointHorizontalSlices
    {A₀ A₁ c : ℝ}
    (hA₁ : A₁ ≤ devaneyRadius A₀)
    (hRc : devaneyRadius A₀ < c)
    (hX : devaneyRadius A₀ <
      A₀ - typeBWStar A₁ c (devaneyRadius A₀) ^ 2 - devaneyRadius A₀)
    (hW : typeBWStar A₁ c (devaneyRadius A₀) ≤ devaneyRadius A₀) :
    HasDisjointHorizontalSlices 2
      (split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm)
      (hypercube 2 (devaneyRadius A₀))
      (hypercube 2 (devaneyRadius A₀)) := by
  set R := devaneyRadius A₀
  have hA₀ : -1 ≤ A₀ := by linarith [two_lt_of_devaneyRadius_lt_sub hX]
  have hR_pos : 0 < R := devaneyRadius_pos A₀
  have hR_sq : R ^ 2 = A₀ + 2 * R := devaneyRadius_sq hA₀
  rw [hasDisjointHorizontalSlices_iff]
  intro V hV
  obtain ⟨hZV_abs, hWV_abs⟩ := (mem_hypercube2_iff.mp hV).1, (mem_hypercube2_iff.mp hV).2
  obtain ⟨hZV_lo, hZV_hi⟩ := abs_le.mp hZV_abs
  have hs_abs : |-V 1| ≤ R := by simpa using hWV_abs
  let I_u := hypercube 2 R
  let I_s := hypercube 2 R
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp (isCompact_hypercube 2 R)
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp (isCompact_hypercube 2 R)
  let branchSign : Fin 2 → ℝ
    | 0 => 1
    | 1 => -1
  have h_w_mem : ∀ Y Z : ℝ, |Y| ≤ R → |Z| ≤ R →
      |typeBGammaW A₁ c Y Z (-V 1)| ≤ R := by
    intro Y Z hY hZ
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (abs_le.mp ((abs_typeBGammaW_le_typeBWStar hRc hY hZ hs_abs).trans hW)).1
    · calc typeBGammaW A₁ c Y Z (-V 1)
          ≤ typeBWMax A₁ c R := typeBGammaW_le_typeBWMax hA₁ hR_pos.le hRc hY hZ hs_abs
        _ ≤ |typeBWMax A₁ c R| := le_abs_self _
        _ ≤ typeBWStar A₁ c R := le_max_left _ _
        _ ≤ R := hW
  have hex : ∀ (u : I_u) (i : Fin 2), ∃ s : I_s,
      A₀ - (s.1 0 ^ 2 + s.1 1 ^ 2) - u.1 0 = V 0 ∧
      A₁ - 2 * s.1 0 * s.1 1 - u.1 1 + 2 * c * s.1 1 = V 1 ∧
      0 < branchSign i * s.1 0 := by
    intro u i
    obtain ⟨hX_abs, hY_abs⟩ := (mem_hypercube2_iff.mp u.2).1, (mem_hypercube2_iff.mp u.2).2
    obtain ⟨hX_lo, hX_hi⟩ := abs_le.mp hX_abs
    let K : ℝ := (u.1 1 + V 1 - A₁) / 2
    let g : ℝ → ℝ := fun z ↦ z ^ 2 + K ^ 2 / (c - z) ^ 2
    let T : ℝ := A₀ - u.1 0 - V 0
    have hw_eq_K : ∀ z : ℝ, typeBGammaW A₁ c (u.1 1) z (-V 1) = K / (c - z) := by
      intro z
      rw [typeBGammaW_def, ← div_div]
      dsimp [K]
      congr 1
      ring
    have hg0_lt : g 0 < T := by
      have hw0_abs : |typeBGammaW A₁ c (u.1 1) 0 (-V 1)| ≤ typeBWStar A₁ c R :=
        abs_typeBGammaW_le_typeBWStar hRc hY_abs (by simp [hR_pos.le]) hs_abs
      have hw0_sq : (K / (c - 0)) ^ 2 ≤ typeBWStar A₁ c R ^ 2 := by
        rw [← hw_eq_K 0]
        have habs : |typeBWStar A₁ c R| = typeBWStar A₁ c R :=
          abs_of_nonneg (typeBWStar_nonneg A₁ c R)
        exact sq_le_sq.mpr (habs.symm ▸ hw0_abs)
      have hg0 : g 0 = (K / (c - 0)) ^ 2 := by dsimp [g]; ring
      dsimp [T]
      linarith
    have hgR_ge : T ≤ g R := by
      have hnn : 0 ≤ K ^ 2 / (c - R) ^ 2 := by positivity
      dsimp [g, T]; linarith
    have hg_negR_ge : T ≤ g (-R) := by
      have hnn : 0 ≤ K ^ 2 / (c - -R) ^ 2 := by positivity
      dsimp [g, T]; nlinarith
    have hg_contOn : ContinuousOn g (Icc (-R) R) := by
      refine (continuousOn_pow 2).add (continuousOn_const.div ?_ ?_)
      · exact (continuousOn_const.sub continuousOn_id).pow 2
      · intro z hz; exact pow_ne_zero 2 (by linarith [hz.2])
    fin_cases i
    · obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hR_pos.le
        (hg_contOn.mono (Icc_subset_Icc_left (by linarith))) ⟨hg0_lt.le, hgR_ge⟩
      have hz_pos : 0 < z := lt_of_le_of_ne hz_mem.1 (by rintro rfl; exact hg0_lt.ne hz_eq)
      have hz_abs : |z| ≤ R := abs_le.mpr ⟨by linarith [hz_mem.1], hz_mem.2⟩
      let w : ℝ := typeBGammaW A₁ c (u.1 1) z (-V 1)
      have hw_abs : |w| ≤ R := h_w_mem (u.1 1) z hY_abs hz_abs
      refine ⟨⟨vec2 z w, mem_hypercube2_iff.mpr ⟨by simpa using hz_abs, by simpa using hw_abs⟩⟩,
        ?_, ?_, ?_⟩
      · simp only [vec2_zero, vec2_one]
        have hgw : w ^ 2 = K ^ 2 / (c - z) ^ 2 := by dsimp [w]; rw [hw_eq_K z, div_pow]
        dsimp [g, T] at hz_eq
        linarith
      · simp only [vec2_zero, vec2_one]
        exact (eq_typeBGammaW_iff (hz_mem.2.trans_lt hRc)).mpr rfl
      · simp [branchSign, hz_pos]
    · obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (by linarith : -R ≤ 0)
        (hg_contOn.mono (Icc_subset_Icc_right hR_pos.le)) ⟨hg0_lt.le, hg_negR_ge⟩
      have hz_neg : z < 0 := lt_of_le_of_ne hz_mem.2 (by rintro rfl; exact hg0_lt.ne hz_eq)
      have hz_abs : |z| ≤ R := abs_le.mpr ⟨hz_mem.1, by linarith [hz_mem.2]⟩
      let w : ℝ := typeBGammaW A₁ c (u.1 1) z (-V 1)
      have hw_abs : |w| ≤ R := h_w_mem (u.1 1) z hY_abs hz_abs
      refine ⟨⟨vec2 z w, mem_hypercube2_iff.mpr ⟨by simpa using hz_abs, by simpa using hw_abs⟩⟩,
        ?_, ?_, ?_⟩
      · simp only [vec2_zero, vec2_one]
        have hgw : w ^ 2 = K ^ 2 / (c - z) ^ 2 := by dsimp [w]; rw [hw_eq_K z, div_pow]
        dsimp [g, T] at hz_eq
        linarith
      · simp only [vec2_zero, vec2_one]
        exact (eq_typeBGammaW_iff ((hz_mem.2.trans hR_pos.le).trans_lt hRc)).mpr rfl
      · simp [branchSign]; linarith
  choose ψ hψ using hex
  have h_unique : ∀ (u : I_u) (s : I_s),
      A₀ - (s.1 0 ^ 2 + s.1 1 ^ 2) - u.1 0 = V 0 →
      A₁ - 2 * s.1 0 * s.1 1 - u.1 1 + 2 * c * s.1 1 = V 1 →
      (0 ≤ s.1 0 → s = ψ u 0) ∧ (s.1 0 ≤ 0 → s = ψ u 1) := by
    intro u s eq0 eq1
    obtain ⟨hX_abs, hY_abs⟩ := (mem_hypercube2_iff.mp u.2).1, (mem_hypercube2_iff.mp u.2).2
    let K : ℝ := (u.1 1 + V 1 - A₁) / 2
    let g : ℝ → ℝ := fun z ↦ z ^ 2 + K ^ 2 / (c - z) ^ 2
    let T : ℝ := A₀ - u.1 0 - V 0
    have hw_eq_K : ∀ z : ℝ, typeBGammaW A₁ c (u.1 1) z (-V 1) = K / (c - z) := by
      intro z
      rw [typeBGammaW_def, ← div_div]
      dsimp [K]
      congr 1
      ring
    have hg0_lt : g 0 < T := by
      obtain ⟨_, hx_hi⟩ := abs_le.mp hX_abs
      have hw0_abs : |typeBGammaW A₁ c (u.1 1) 0 (-V 1)| ≤ typeBWStar A₁ c R :=
        abs_typeBGammaW_le_typeBWStar hRc hY_abs (by simp [hR_pos.le]) hs_abs
      have hw0_sq : (K / (c - 0)) ^ 2 ≤ typeBWStar A₁ c R ^ 2 := by
        rw [← hw_eq_K 0]
        have habs : |typeBWStar A₁ c R| = typeBWStar A₁ c R :=
          abs_of_nonneg (typeBWStar_nonneg A₁ c R)
        exact sq_le_sq.mpr (habs.symm ▸ hw0_abs)
      have hg0 : g 0 = (K / (c - 0)) ^ 2 := by dsimp [g]; ring
      dsimp [T]; linarith
    have h_sol_gw : ∀ t : I_s,
        A₀ - (t.1 0 ^ 2 + t.1 1 ^ 2) - u.1 0 = V 0 →
        A₁ - 2 * t.1 0 * t.1 1 - u.1 1 + 2 * c * t.1 1 = V 1 →
        t.1 1 = K / (c - t.1 0) ∧ g (t.1 0) = T := by
      intro t ht0 ht1
      have htz_hi : t.1 0 ≤ R := (abs_le.mp (mem_hypercube2_iff.mp t.2).1).2
      have htw : t.1 1 = K / (c - t.1 0) := by
        rw [← hw_eq_K]; exact (eq_typeBGammaW_iff (htz_hi.trans_lt hRc)).mp ht1
      refine ⟨htw, ?_⟩
      dsimp [g, T]
      rw [← div_pow, ← htw]
      linarith
    obtain ⟨hsw, hsg⟩ := h_sol_gw s eq0 eq1
    obtain ⟨hψ0w, hψ0g⟩ := h_sol_gw (ψ u 0) (hψ u 0).1 (hψ u 0).2.1
    obtain ⟨hψ1w, hψ1g⟩ := h_sol_gw (ψ u 1) (hψ u 1).1 (hψ u 1).2.1
    have h_pos_uniq : ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ < z₂ → z₂ ≤ R →
        g z₁ = T → g z₂ = T → False := by
      intro z₁ z₂ hz1_nn hlt hz2_hi hg1 hg2
      have hz1_pos : 0 < z₁ := lt_of_le_of_ne hz1_nn (by rintro rfl; exact hg0_lt.ne hg1)
      have hz2_pos : 0 < z₂ := hz1_pos.trans hlt
      let b : ℝ := z₁ / z₂
      let a : ℝ := 1 - b
      have hb : 0 < b := div_pos hz1_pos hz2_pos
      have ha : 0 < a := by dsimp [a, b]; rw [sub_pos, div_lt_one hz2_pos]; exact hlt
      have hab : a + b = 1 := sub_add_cancel 1 b
      have hcomb : a * 0 + b * z₂ = z₁ := by
        dsimp [b]; simp [div_mul_cancel₀ _ hz2_pos.ne']
      have hconv : g (a * 0 + b * z₂) < a * g 0 + b * g z₂ :=
        strictConvex_typeBG (K := K)
          (by linarith : (0 : ℝ) < c) (hz2_hi.trans_lt hRc) hz2_pos.ne ha hb hab
      rw [hcomb, hg1, hg2] at hconv
      have hag : a * g 0 < a * T := mul_lt_mul_of_pos_left hg0_lt ha
      have hsum : (a + b) * T = a * T + b * T := add_mul a b T
      rw [hab, one_mul] at hsum
      linarith
    have h_neg_uniq : ∀ z₁ z₂ : ℝ, -R ≤ z₁ → z₁ < z₂ → z₂ ≤ 0 →
        g z₁ = T → g z₂ = T → False := by
      intro z₁ z₂ hz1_lo hlt hz2_np hg1 hg2
      have hz2_neg : z₂ < 0 := lt_of_le_of_ne hz2_np (by rintro rfl; exact hg0_lt.ne hg2)
      have hz1_neg : z₁ < 0 := hlt.trans hz2_neg
      let a : ℝ := z₂ / z₁
      let b : ℝ := 1 - a
      have ha : 0 < a := div_pos_of_neg_of_neg hz2_neg hz1_neg
      have hb : 0 < b := by
        dsimp [b, a]
        have : z₂ / z₁ < 1 := (div_lt_one_of_neg hz1_neg).mpr hlt
        linarith
      have hab : a + b = 1 := add_sub_cancel a 1
      have hcomb : a * z₁ + b * 0 = z₂ := by
        dsimp [a]; simp [div_mul_cancel₀ _ hz1_neg.ne]
      have hconv : g (a * z₁ + b * 0) < a * g z₁ + b * g 0 :=
        strictConvex_typeBG (K := K)
          (by linarith : z₁ < c)
          (by linarith : (0 : ℝ) < c) hz1_neg.ne ha hb hab
      rw [hcomb, hg1, hg2] at hconv
      have hbg : b * g 0 < b * T := mul_lt_mul_of_pos_left hg0_lt hb
      have hsum : (a + b) * T = a * T + b * T := add_mul a b T
      rw [hab, one_mul] at hsum
      linarith
    refine ⟨fun hs_nn ↦ ?_, fun hs_np ↦ ?_⟩
    · have hψ0_nn : 0 ≤ (ψ u 0).1 0 := by
        have h := (hψ u 0).2.2; simp [branchSign] at h; linarith
      have hs_hi : s.1 0 ≤ R := (abs_le.mp (mem_hypercube2_iff.mp s.2).1).2
      have hψ0_hi : (ψ u 0).1 0 ≤ R := (abs_le.mp (mem_hypercube2_iff.mp (ψ u 0).2).1).2
      have hz_eq : s.1 0 = (ψ u 0).1 0 := by
        rcases lt_trichotomy (s.1 0) ((ψ u 0).1 0) with hlt | heq | hgt
        · exact False.elim (h_pos_uniq _ _ hs_nn hlt hψ0_hi hsg hψ0g)
        · exact heq
        · exact False.elim (h_pos_uniq _ _ hψ0_nn hgt hs_hi hψ0g hsg)
      exact Subtype.ext (ext_fin2 hz_eq (by rw [hsw, hψ0w, hz_eq]))
    · have hψ1_np : (ψ u 1).1 0 ≤ 0 := by
        have h := (hψ u 1).2.2; simp [branchSign] at h; linarith
      have hs_lo : -R ≤ s.1 0 := (abs_le.mp (mem_hypercube2_iff.mp s.2).1).1
      have hψ1_lo : -R ≤ (ψ u 1).1 0 := (abs_le.mp (mem_hypercube2_iff.mp (ψ u 1).2).1).1
      have hz_eq : s.1 0 = (ψ u 1).1 0 := by
        rcases lt_trichotomy (s.1 0) ((ψ u 1).1 0) with hlt | heq | hgt
        · exact False.elim (h_neg_uniq _ _ hs_lo hlt hψ1_np hsg hψ1g)
        · exact heq
        · exact False.elim (h_neg_uniq _ _ hψ1_lo hgt hs_np hψ1g hsg)
      exact Subtype.ext (ext_fin2 hz_eq (by rw [hsw, hψ1w, hz_eq]))
  have hψ_cont : ∀ i : Fin 2, Continuous fun u : I_u ↦ ψ u i := by
    intro i
    let G : Set (I_u × I_s) :=
      {p | A₀ - (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) - p.1.1 0 = V 0} ∩
      {p | A₁ - 2 * p.2.1 0 * p.2.1 1 - p.1.1 1 + 2 * c * p.2.1 1 = V 1} ∩
      {p | 0 ≤ branchSign i * p.2.1 0}
    have cu0 : Continuous fun p : I_u × I_s ↦ p.1.1 0 :=
      (continuous_coord 0).comp (continuous_subtype_val.comp continuous_fst)
    have cu1 : Continuous fun p : I_u × I_s ↦ p.1.1 1 :=
      (continuous_coord 1).comp (continuous_subtype_val.comp continuous_fst)
    have cs0 : Continuous fun p : I_u × I_s ↦ p.2.1 0 :=
      (continuous_coord 0).comp (continuous_subtype_val.comp continuous_snd)
    have cs1 : Continuous fun p : I_u × I_s ↦ p.2.1 1 :=
      (continuous_coord 1).comp (continuous_subtype_val.comp continuous_snd)
    have hG_closed : IsClosed G := by
      refine ((isClosed_eq ?_ continuous_const).inter
        (isClosed_eq ?_ continuous_const)).inter
        (isClosed_le continuous_const ?_)
      · exact (continuous_const.sub ((cs0.pow 2).add (cs1.pow 2))).sub cu0
      · exact (((continuous_const.sub ((continuous_const.mul cs0).mul cs1)).sub cu1).add
          (continuous_const.mul cs1))
      · exact continuous_const.mul cs0
    refine continuous_of_isClosed_graph hG_closed fun u s ↦ ⟨?_, ?_⟩
    · rintro ⟨⟨eq0, eq1⟩, hsign⟩
      simp only [mem_ofPred_eq] at eq0 eq1 hsign
      fin_cases i
      · simp only [branchSign, one_mul] at hsign
        exact (h_unique u s eq0 eq1).1 hsign
      · simp only [branchSign, neg_one_mul] at hsign
        exact (h_unique u s eq0 eq1).2 (by linarith)
    · rintro rfl
      exact ⟨⟨(hψ u i).1, (hψ u i).2.1⟩, (hψ u i).2.2.le⟩
  let hSlice : Fin 2 → Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ {p ∈ hypercylinder I_u I_s |
      ∃ hu : p.1 ∈ I_u, p.2 = (ψ ⟨p.1, hu⟩ i : EuclideanSpace ℝ (Fin 2))}
  refine ⟨hSlice, ?_, ?_, ?_⟩
  · intro i
    exact isHorizontalSlice_iff.mpr ⟨fun u ↦ ψ u i, hψ_cont i, rfl⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨u, s⟩ ⟨_, hu, hs_i⟩ ⟨_, _, hs_j⟩
    have heq : (ψ ⟨u, hu⟩ i).1 = (ψ ⟨u, hu⟩ j).1 := hs_i.symm.trans hs_j
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.mk_one] at heq
      have h0 := (hψ ⟨u, hu⟩ 0).2.2
      have h1 := (hψ ⟨u, hu⟩ 1).2.2
      simp only [branchSign, one_mul, neg_one_mul] at h0 h1
      rw [heq] at h0
      linarith
    · simp only [Fin.mk_one, Fin.zero_eta] at heq
      have h0 := (hψ ⟨u, hu⟩ 0).2.2
      have h1 := (hψ ⟨u, hu⟩ 1).2.2
      simp only [branchSign, one_mul, neg_one_mul] at h0 h1
      rw [← heq] at h0
      linarith
    · exact hij rfl
  · ext ⟨u, s⟩
    rw [mem_henonMapIIITransformed_inter_hypercylinder_iff, mem_iUnion]
    constructor
    · rintro ⟨hu, hs, eq0, eq1⟩
      rcases le_total 0 (s 0) with hnn | hnp
      · refine ⟨0, mem_hypercylinder_iff.mpr ⟨hu, hs⟩, hu, ?_⟩
        exact congr_arg Subtype.val ((h_unique ⟨u, hu⟩ ⟨s, hs⟩ eq0 eq1).1 hnn)
      · refine ⟨1, mem_hypercylinder_iff.mpr ⟨hu, hs⟩, hu, ?_⟩
        exact congr_arg Subtype.val ((h_unique ⟨u, hu⟩ ⟨s, hs⟩ eq0 eq1).2 hnp)
    · rintro ⟨i, _, hu', hs_eq⟩
      dsimp only at hu' hs_eq ⊢
      rw [hs_eq]
      exact ⟨hu', (ψ ⟨u, hu'⟩ i).2, (hψ ⟨u, hu'⟩ i).1, (hψ ⟨u, hu'⟩ i).2.1⟩

/-! ### Non-Degenerate Asymmetric Witness -/

/-- Concrete non-degenerate Type-B witness $(A_0, A_1, c) = (24, 2, 10)$ ($a_0 = 26$, $a_1 = 22$,
$R = 6$, $W^* = 7/4$) satisfying all Type-B horseshoe bounds simultaneously. -/
theorem typeB_witness_24_2_10 :
    let A₀ : ℝ := 24
    let A₁ : ℝ := 2
    let c : ℝ := 10
    let R : ℝ := devaneyRadius A₀
    A₁ ≠ 0 ∧ R = 6 ∧ typeBWStar A₁ c R = 7 / 4 ∧
    A₁ ≤ R ∧ R < c ∧
    R < A₀ - typeBWStar A₁ c R ^ 2 - R ∧
    typeBWStar A₁ c R ≤ R ∧
    HasDisjointHorizontalSlices 2
      (split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm)
      (hypercube 2 R) (hypercube 2 R) := by
  dsimp only
  have hR : devaneyRadius 24 = 6 := by
    rw [devaneyRadius_def]
    have h25 : (1 : ℝ) + 24 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
    norm_num
  have hWStar : typeBWStar 2 10 (devaneyRadius 24) = 7 / 4 := by
    rw [hR, typeBWStar_def, typeBWMax_def, typeBWMin_def]
    norm_num
  have hA₁ : (2 : ℝ) ≤ devaneyRadius 24 := by rw [hR]; norm_num
  have hRc : devaneyRadius 24 < 10 := by rw [hR]; norm_num
  have hX : devaneyRadius 24 <
      24 - typeBWStar 2 10 (devaneyRadius 24) ^ 2 - devaneyRadius 24 := by
    rw [hWStar, hR]; norm_num
  have hW : typeBWStar 2 10 (devaneyRadius 24) ≤ devaneyRadius 24 := by
    rw [hWStar, hR]; norm_num
  exact ⟨by norm_num, hR, hWStar, hA₁, hRc, hX, hW,
    henonMapIIITransformed_typeB_hasDisjointHorizontalSlices hA₁ hRc hX hW⟩

/-! ### Intermediate-Display Boundary Counterexamples -/

/-- Counterexample showing that the signed lower bound $W^{\min} \le \Gamma_W(Y; Z, s)$ fails when
$A_1 < -2 R$, even when all three Type-B parameter inequalities hold: at $(A_0, A_1, c) =
(24, -20, 100)$ ($R = 6$, $W^* = 8/47 \le 6$), $(Y, Z, s) = (-6, -6, 6) \in [-R, R]^3$ gives
$\Gamma_W(-6; -6, 6) = 2/53 < 2/47 = W^{\min}$. -/
theorem not_typeBWMin_le_typeBGammaW_of_neg_A₁ :
    let A₀ : ℝ := 24
    let A₁ : ℝ := -20
    let c : ℝ := 100
    let R : ℝ := devaneyRadius A₀
    A₁ ≤ R ∧ R < c ∧
    R < A₀ - typeBWStar A₁ c R ^ 2 - R ∧
    typeBWStar A₁ c R ≤ R ∧
    |-R| ≤ R ∧ |R| ≤ R ∧
    typeBGammaW A₁ c (-R) (-R) R < typeBWMin A₁ c R := by
  dsimp only
  have hR : devaneyRadius 24 = 6 := by
    rw [devaneyRadius_def]
    have h25 : (1 : ℝ) + 24 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]; norm_num
  have hW : typeBWStar (-20) 100 6 = 8 / 47 := by
    rw [typeBWStar_def, typeBWMax_def, typeBWMin_def]; norm_num
  rw [hR, hW, typeBGammaW_def, typeBWMin_def]
  norm_num

/-- Counterexample showing that for $|W| = R > W^*$ at $(A_0, A_1, c) = (24, 2, 10)$ ($R = 6$,
$W^* = 7/4$), the section $H(Y, W; V)$ at $W = 6$ and $Z_V = 6$ is empty rather than two disjoint
horizontal slices (confirming the necessity of $|W| \le W^*$, which holds on $L(X, Z; V)$). -/
theorem typeBSetH_empty_at_boundary_W :
    let A₀ : ℝ := 24
    let R : ℝ := devaneyRadius A₀
    vec2 0 R ∈ hypercube 2 R ∧
    vec2 R 0 ∈ hypercube 2 R ∧
    typeBSetH A₀ R (vec2 0 R) (vec2 R 0) = ∅ := by
  dsimp only
  have hR : devaneyRadius 24 = 6 := by
    rw [devaneyRadius_def]
    have h25 : (1 : ℝ) + 24 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_hypercube2_iff, hR]; simp
  · rw [mem_hypercube2_iff, hR]; simp
  · ext xz
    simp only [mem_typeBSetH_iff, mem_hypercube2_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxz heq
    rw [hR] at hxz
    rw [hR, vec2_one, vec2_zero] at heq
    obtain ⟨hx_lo, _⟩ := abs_le.mp hxz.1
    nlinarith [sq_nonneg (xz 1)]

/-! ### Full-Shift Topological Semi-Conjugacies in Type-B Coordinates -/

private theorem split4_2_2_image_hypercube_typeB (r : ℝ) :
    split4_2_2 '' hypercube 4 r = hypercylinder (hypercube 2 r) (hypercube 2 r) := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_hypercube_iff, mem_hypercylinder_iff]
  constructor
  · rintro ⟨p, hp, hsplit⟩
    rw [split4_2_2_apply] at hsplit
    have hu : u = vec2 (p 0) (p 1) := (Prod.mk.inj hsplit).1.symm
    have hv : v = vec2 (p 2) (p 3) := (Prod.mk.inj hsplit).2.symm
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simpa [hu] using hp 0
      · simpa [hu] using hp 1
    · fin_cases i
      · simpa [hv] using hp 2
      · simpa [hv] using hp 3
  · rintro ⟨hu, hv⟩
    refine ⟨vec4 (u 0) (u 1) (v 0) (v 1), fun i ↦ ?_, by simp [vec2_eta]⟩
    fin_cases i
    · simpa using hu 0
    · simpa using hu 1
    · simpa using hv 0
    · simpa using hv 1

/-- Under the Type-B parameter bounds, the transformed four-dimensional homeomorphism $F$ admits a
nonempty compact invariant set $\Lambda_F \subseteq \bigcap_{k \in \mathbb{Z}} F^k([-R, R]^4)$ on
which $F|_{\Lambda_F}$ is semi-conjugate to the full shift on two symbols. -/
theorem henonMapIIITransformed_typeB_semiconj_twoShift {A₀ A₁ c : ℝ}
    (hA₁ : A₁ ≤ devaneyRadius A₀) (hRc : devaneyRadius A₀ < c)
    (hX : devaneyRadius A₀ <
      A₀ - typeBWStar A₁ c (devaneyRadius A₀) ^ 2 - devaneyRadius A₀)
    (hW : typeBWStar A₁ c (devaneyRadius A₀) ≤ devaneyRadius A₀) :
    let F := henonMapIIITransformedHomeomorph A₀ A₁ c
    let R_F := hypercube 4 (devaneyRadius A₀)
    ∃ (Λ_F : Set (EuclideanSpace ℝ (Fin 4))) (hmaps : MapsTo F Λ_F Λ_F),
      Λ_F.Nonempty ∧ IsCompact Λ_F ∧ F '' Λ_F = Λ_F ∧
      Λ_F ⊆ (⋂ k : ℤ, ⇑(F ^ k) '' R_F) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ))
        (hmaps.restrict F Λ_F Λ_F) := by
  have hR_pos : 0 < devaneyRadius A₀ := devaneyRadius_pos A₀
  refine exists_invariant_semiconj_fullShift_of_split split4_2_2
    (henonMapIIITransformedHomeomorph A₀ A₁ c) (split4_2_2_image_hypercube_typeB _)
    (isTopologicalDisk_hypercube hR_pos) (isTopologicalDisk_hypercube hR_pos) ?_
  have hfn :
      ⇑(split4_2_2.symm.trans ((henonMapIIITransformedHomeomorph A₀ A₁ c).trans split4_2_2)) =
      split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapIIITransformed_typeB_hasDisjointHorizontalSlices hA₁ hRc hX hW

/-- Pulling back `henonMapIIITransformed_typeB_semiconj_twoShift` along `typeBCoordHomeomorph`
yields a nonempty compact $f_{\mathrm{III}}$-invariant set inside $\bigcap_{k \in \mathbb{Z}}
f_{\mathrm{III}}^k(T^{-1}([-R, R]^4))$ semi-conjugate to the full shift on two symbols. -/
theorem henonMapIII_typeB_semiconj_twoShift {a₀ a₁ c : ℝ}
    (hA₁ : (a₀ - a₁) / 2 ≤ devaneyRadius ((a₀ + a₁) / 2))
    (hRc : devaneyRadius ((a₀ + a₁) / 2) < c)
    (hX : devaneyRadius ((a₀ + a₁) / 2) < (a₀ + a₁) / 2 -
      typeBWStar ((a₀ - a₁) / 2) c (devaneyRadius ((a₀ + a₁) / 2)) ^ 2 -
      devaneyRadius ((a₀ + a₁) / 2))
    (hW : typeBWStar ((a₀ - a₁) / 2) c (devaneyRadius ((a₀ + a₁) / 2)) ≤
      devaneyRadius ((a₀ + a₁) / 2)) :
    let f := henonMapIIIHomeomorph a₀ a₁ c
    let R := devaneyRadius ((a₀ + a₁) / 2)
    let D := typeBCoordHomeomorph.symm '' hypercube 4 R
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 4))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' D) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  let A₀ := (a₀ + a₁) / 2
  let A₁ := (a₀ - a₁) / 2
  let R := devaneyRadius A₀
  have hR_pos : 0 < R := devaneyRadius_pos A₀
  let splitB := typeBCoordHomeomorph.trans split4_2_2
  have hD : splitB '' (typeBCoordHomeomorph.symm '' hypercube 4 R) =
      hypercylinder (hypercube 2 R) (hypercube 2 R) := by
    rw [← split4_2_2_image_hypercube_typeB R, ← image_comp]
    congr 1
    funext p
    simp [splitB]
  have hconj : ⇑(splitB.symm.trans ((henonMapIIIHomeomorph a₀ a₁ c).trans splitB)) =
      split4_2_2 ∘ henonMapIIITransformed A₀ A₁ c ∘ split4_2_2.symm := by
    funext q
    simp only [splitB, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
      coe_henonMapIIIHomeomorph, Function.comp_apply]
    rw [typeBCoord_semiconj_henonMapIII a₀ a₁ c, typeBCoordHomeomorph.apply_symm_apply]
  refine exists_invariant_semiconj_fullShift_of_split splitB (henonMapIIIHomeomorph a₀ a₁ c)
    hD (isTopologicalDisk_hypercube hR_pos) (isTopologicalDisk_hypercube hR_pos) ?_
  rw [hconj]
  exact henonMapIIITransformed_typeB_hasDisjointHorizontalSlices hA₁ hRc hX hW

end Papers.arxiv_2509_08251
