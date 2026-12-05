module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An Isometric Embedding of
   the $\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the
   Gromov-Hausdorff Space", arXiv:2502.19746, https://arxiv.org/abs/2502.19746. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2502_19746.SumSpace

/-!
# Rigidity of Low-Distortion Correspondences and Theorem 1.3 ($\mathfrak{S}_{r,n}$ Isometry)

This module formalizes the four-step lower-bound rigidity argument and Theorem 1.3 of Takuma
Byakuno, *An Isometric Embedding of the $\ell^\infty$ product space of two bounded subspaces of the
Gromov-Hausdorff Space into the Gromov-Hausdorff Space*
(`GHBs2GHBs.tex`, `arXiv:2502.19746`):

Given $r > 0$, $n \ge 1$, $X, Y \in (\mathcal{M}_{\le r})^n$, and any metric correspondence
$R \in \mathrm{GHC}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y))$ with
$\mathrm{dis}(R) < 2r$:

1. **Step 1**: `R` restricts to an involutive bijection `baseMap` on the base pair
   $X_0 = Y_0 = \{p^1, p^{-1}\}$, satisfying $R(p^1) = R^{-1}(p^1)$,
   $R(p^{-1}) = R^{-1}(p^{-1})$, and $R(p^1) = -R(p^{-1})$.
2. **Step 2**: `R` induces a permutation `blockPerm` of `Fin n` ($\{0, \dots, n - 1\}$) such that
   $R[X_k] \subseteq Y_{\sigma(k)}$ and $R^{-1}[Y_k] \subseteq X_{\sigma^{-1}(k)}$.
3. **Step 3**: `blockPerm` is the identity permutation (fixing `0 : Fin n`, corresponding to the
   first block, and hence `k ↦ k` for all `k : Fin n`).
4. **Step 4**: Each slice $R_k = R \cap (X_k \times Y_k)$ is a metric correspondence between $X_k$
   and $Y_k$ with $\mathrm{dis}(R_k) \le \mathrm{dis}(R)$, yielding the lower bound
   $\max_{k=1,\dots,n} d_{\mathrm{GH}}(X_k, Y_k) \le
   d_{\mathrm{GH}}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y))$.

Combining with `GromovHausdorff.dist_ghSum_le` establishes Theorem 1.3:
$\mathfrak{S}_{r,n} : (\mathcal{M}_{\le r})^n \to \mathcal{B}(5rn)$ is an isometric embedding.

## Main declarations

- `GromovHausdorff.ghSumBaseMap`, `GromovHausdorff.ghSumBaseMap_not`,
  `GromovHausdorff.ghSumBaseMap_relInv`: Step 1 base-layer bijection on $X_0 = \{p^1, p^{-1}\}$.
- `GromovHausdorff.ghSumBlockPerm`, `GromovHausdorff.ghSumBlockPerm_eq_one`: Step 2 permutation
  and Step 3 identity rigidity.
- `GromovHausdorff.ghSumBlockSlice`, `GromovHausdorff.isMetricCorrespondence_ghSumBlockSlice`,
  `GromovHausdorff.correspondenceDistortion_ghSumBlockSlice_le`: Step 4 block slices.
- `GromovHausdorff.dist_le_dist_ghSum`, `GromovHausdorff.dist_ghSum_eq`,
  `GromovHausdorff.dist_ghSum_eq_sup`: lower bound and exact $\ell^\infty$ distance formula.
- `GromovHausdorff.isometry_ghSum`, `GromovHausdorff.isometry_ghSumSphere`,
  `GromovHausdorff.isometry_ghSumSphere_piLp`,
  `GromovHausdorff.exists_isometry_power_ghBall_to_ghSphere`: Theorem 1.3 isometric embeddings into
  $\mathcal{B}(5rn)$.

## Source correspondence

In `GHBs2GHBs.tex`:
- Section 3, Step 1 (`lines 268–323`): `GromovHausdorff.ghSumBaseMap`,
  `GromovHausdorff.mem_ghSumBase_iff`, `GromovHausdorff.ghSumBaseMap_not`,
  `GromovHausdorff.ghSumBaseMap_relInv`, `GromovHausdorff.relImage_base_singleton`.
- Section 3, Step 2 (`lines 325–372`, `\label{setcorr}`): `GromovHausdorff.ghSumBlockPerm`,
  `GromovHausdorff.ghSumBlockPerm_eq_of_mem`, `GromovHausdorff.ghSumBlockPerm_symm_eq_of_mem`.
- Section 3, Step 3 (`lines 374–391`): `GromovHausdorff.ghSumBlockPerm_zero`,
  `GromovHausdorff.ghSumBlockPerm_eq_one`.
- Section 3, Step 4 (`lines 393–404`): `GromovHausdorff.ghSumBlockSlice`,
  `GromovHausdorff.isMetricCorrespondence_ghSumBlockSlice`,
  `GromovHausdorff.correspondenceDistortion_ghSumBlockSlice_le`,
  `GromovHausdorff.dist_le_dist_ghSum`.
- Section 1, Theorem 1.3 (`lines 136–150`, `\label{theorem1}`):
  `GromovHausdorff.dist_ghSum_eq`, `GromovHausdorff.dist_ghSum_eq_sup`,
  `GromovHausdorff.isometry_ghSum`, `GromovHausdorff.isometry_ghSumSphere`,
  `GromovHausdorff.isometry_ghSumSphere_piLp`,
  `GromovHausdorff.exists_isometry_power_ghBall_to_ghSphere`.

-/

public section

open Metric Set GromovHausdorff

namespace Papers.arxiv_2502_19746

section RigiditySteps

variable {r : ℝ} {hr : 0 < r} {n : ℕ} {X Y : Fin n → ghBall r}
variable {R : Set (GHSumCarrier hr X × GHSumCarrier hr Y)}

/-! ### Step 1: Base-Pair Rigidity on $X_0 = \{p^1, p^{-1}\}$ -/

private lemma mem_base_of_mem_R_base (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {b : Bool} {q : GHSumCarrier hr Y}
    (hq : (.base b, q) ∈ R) : ∃ b' : Bool, q = .base b' := by
  by_contra hnot
  cases q with
  | base b' => exact hnot ⟨b', rfl⟩
  | block k y =>
    obtain ⟨z, hz⟩ := (isMetricCorrespondence_iff.1 hR).1 (.base (!b))
    have hdis_bd : |dist (.base b : GHSumCarrier hr X) (.base (!b)) - dist (.block k y) z| ≤
        correspondenceDistortion R :=
      abs_dist_sub_le_correspondenceDistortion_of_compact hq hz
    have hbase : dist (.base b : GHSumCarrier hr X) (.base (!b)) = 3 * r := by
      simp
    have hyz_lt : dist (.block k y) z < 5 * r := by
      have h1 := (abs_le.1 hdis_bd).1
      linarith
    have hlayer : (GHSumCarrier.block k y : GHSumCarrier hr Y).layer = z.layer := by
      by_contra hne
      have h5 := GHSumCarrier.five_mul_le_dist_of_layer_ne hne
      linarith
    cases z with
    | base _ => simp at hlayer
    | block l z' =>
      have hk : k = l := Fin.ext (by simpa using hlayer)
      subst hk
      have hdiam : dist y z' ≤ r := by
        have hd1 : dist y z' ≤ ghDiam (Y k : GHSpace) := by
          rw [ghDiam_def]
          exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ z')
        exact hd1.trans (mem_ghBall_iff.1 (Y k).2)
      have hdis_bd2 :
          |dist (.base b : GHSumCarrier hr X) (.base (!b)) -
              dist (GHSumCarrier.block k y : GHSumCarrier hr Y) (.block k z')| ≤
            correspondenceDistortion R :=
        abs_dist_sub_le_correspondenceDistortion_of_compact hq hz
      have h2 := (abs_le.1 hdis_bd2).2
      rw [hbase, GHSumCarrier.dist_block_same] at h2
      linarith

private lemma base_unique_of_mem_R (hdis : correspondenceDistortion R < 2 * r)
    {b b₁ b₂ : Bool} (h₁ : (.base b, .base b₁) ∈ R) (h₂ : (.base b, .base b₂) ∈ R) :
    b₁ = b₂ := by
  by_contra hne
  have hdis_bd := abs_dist_sub_le_correspondenceDistortion_of_compact h₁ h₂
  have hbase : dist (.base b₁ : GHSumCarrier hr Y) (.base b₂) = 3 * r := by
    simp [hne]
  rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, hbase] at hdis_bd
  linarith

private lemma exists_unique_base_of_mem_R (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (b : Bool) :
    ∃! b' : Bool, (.base b, .base b') ∈ R := by
  obtain ⟨q, hq⟩ := (isMetricCorrespondence_iff.1 hR).1 (.base b)
  obtain ⟨b', rfl⟩ := mem_base_of_mem_R_base hR hdis hq
  exact ⟨b', hq, fun b₂ hb₂ ↦ base_unique_of_mem_R hdis hb₂ hq⟩

/-- The induced map $R : \{p^1, p^{-1}\} \to \{p^1, p^{-1}\}$ on the base layer $X_0$ when
`correspondenceDistortion R < 2 * r`. -/
noncomputable def ghSumBaseMap (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (b : Bool) : Bool :=
  (exists_unique_base_of_mem_R hR hdis b).choose

/-- Membership characterization for `ghSumBaseMap`: `(.base b, q) ∈ R` if and only if
`q = .base (ghSumBaseMap hR hdis b)`. -/
theorem mem_ghSumBase_iff (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (b : Bool) (q : GHSumCarrier hr Y) :
    (.base b, q) ∈ R ↔ q = .base (ghSumBaseMap hR hdis b) := by
  have hspec := (exists_unique_base_of_mem_R hR hdis b).choose_spec
  constructor
  · intro hq
    obtain ⟨b', rfl⟩ := mem_base_of_mem_R_base hR hdis hq
    exact congrArg GHSumCarrier.base (hspec.2 b' hq)
  · rintro rfl
    exact hspec.1

/-- The relational image of `{.base b}` under `R` is the singleton
`{.base (ghSumBaseMap hR hdis b)}`. -/
theorem relImage_base_singleton (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (b : Bool) :
    relImage R {.base b} = {.base (ghSumBaseMap hR hdis b)} := by
  ext q
  simp [mem_ghSumBase_iff hR hdis b q]

/-- `ghSumBaseMap` flips negation on $\{p^1, p^{-1}\}$: $R(p^1) = -R(p^{-1})$. -/
theorem ghSumBaseMap_not (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (b : Bool) :
    ghSumBaseMap hR hdis (!b) = !(ghSumBaseMap hR hdis b) := by
  have h1 : (.base b, .base (ghSumBaseMap hR hdis b)) ∈ R :=
    (mem_ghSumBase_iff hR hdis b _).2 rfl
  have h2 : (.base (!b), .base (ghSumBaseMap hR hdis (!b))) ∈ R :=
    (mem_ghSumBase_iff hR hdis (!b) _).2 rfl
  by_contra hne
  have heq : ghSumBaseMap hR hdis (!b) = ghSumBaseMap hR hdis b := by
    cases hb : ghSumBaseMap hR hdis b <;> cases hnb : ghSumBaseMap hR hdis (!b) <;>
      simp_all
  rw [heq] at h2
  have hdis_bd := abs_dist_sub_le_correspondenceDistortion_of_compact h1 h2
  have hbase : dist (.base b : GHSumCarrier hr X) (.base (!b)) = 3 * r := by
    simp
  rw [hbase, dist_self, sub_zero, abs_of_nonneg (by linarith)] at hdis_bd
  linarith

/-- On the base layer $\{p^1, p^{-1}\}$, `R` and `relInv R` induce the same involution:
$R(p^s) = R^{-1}(p^s)$. -/
theorem ghSumBaseMap_relInv (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (b : Bool) :
    ghSumBaseMap (IsMetricCorrespondence.relInv hR)
      (by simpa only [correspondenceDistortion_relInv] using hdis) b =
      ghSumBaseMap hR hdis b := by
  have hdis_inv : correspondenceDistortion (relInv R) < 2 * r := by
    simpa only [correspondenceDistortion_relInv] using hdis
  let f : Bool → Bool := ghSumBaseMap hR hdis
  let g : Bool → Bool := ghSumBaseMap (IsMetricCorrespondence.relInv hR) hdis_inv
  have hfg : ∀ s : Bool, g (f s) = s := fun s ↦ by
    have hs : (.base s, .base (f s)) ∈ R := (mem_ghSumBase_iff hR hdis s _).2 rfl
    have hinv : (.base (f s), .base s) ∈ relInv R := mem_relInv.2 hs
    have hmem :=
      (mem_ghSumBase_iff (IsMetricCorrespondence.relInv hR) hdis_inv (f s) (.base s)).1 hinv
    exact (GHSumCarrier.base.inj hmem).symm
  have hf_not : f false = !f true := by
    simpa [f] using ghSumBaseMap_not hR hdis true
  have htrue := hfg true
  have hfalse := hfg false
  cases b <;> cases hf0 : f true <;> cases hg0 : g true <;> cases hg1 : g false <;>
    simp_all [f, g]

/-! ### Step 2: Block Correspondence Permutation (`\label{setcorr}`) -/

private lemma block_mem_ne_base (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {k : Fin n} {x : (X k : GHSpace).Rep}
    {q : GHSumCarrier hr Y} (hq : (.block k x, q) ∈ R) :
    ∃ (l : Fin n) (y : (Y l : GHSpace).Rep), q = .block l y := by
  cases q with
  | block l y => exact ⟨l, y, rfl⟩
  | base b' =>
    exfalso
    have hdis_inv : correspondenceDistortion (relInv R) < 2 * r := by
      simpa only [correspondenceDistortion_relInv] using hdis
    let b : Bool := ghSumBaseMap (IsMetricCorrespondence.relInv hR) hdis_inv b'
    have hb_inv : (.base b', .base b) ∈ relInv R :=
      (mem_ghSumBase_iff (IsMetricCorrespondence.relInv hR) hdis_inv b' _).2 rfl
    have hb : (.base b, .base b') ∈ R := mem_relInv.1 hb_inv
    have hdis_bd := abs_dist_sub_le_correspondenceDistortion_of_compact hq hb
    have hblk : dist (.block k x : GHSumCarrier hr X) (.base b) = 5 * r * ((k : ℕ) + 1) := by
      simp
    rw [hblk, dist_self, sub_zero, abs_of_nonneg (by positivity)] at hdis_bd
    have hk1 : (1 : ℝ) ≤ (k : ℕ) + 1 := by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
    have h5 : 5 * r ≤ 5 * r * ((k : ℕ) + 1) := by nlinarith
    linarith

private lemma block_same_target (hdis : correspondenceDistortion R < 2 * r)
    {k : Fin n} {x ξ : (X k : GHSpace).Rep} {l₀ l₁ : Fin n} {y : (Y l₀ : GHSpace).Rep}
    {η : (Y l₁ : GHSpace).Rep} (h₀ : (.block k x, .block l₀ y) ∈ R)
    (h₁ : (.block k ξ, .block l₁ η) ∈ R) : l₀ = l₁ := by
  by_contra hne
  have hdis_bd := abs_dist_sub_le_correspondenceDistortion_of_compact h₀ h₁
  have hlayer : (GHSumCarrier.block l₀ y : GHSumCarrier hr Y).layer ≠
      (GHSumCarrier.block l₁ η : GHSumCarrier hr Y).layer := by
    rw [GHSumCarrier.layer_block, GHSumCarrier.layer_block]
    exact Nat.succ_injective.ne (Fin.val_ne_of_ne hne)
  have h5 : 5 * r ≤ dist (.block l₀ y : GHSumCarrier hr Y) (.block l₁ η) :=
    GHSumCarrier.five_mul_le_dist_of_layer_ne hlayer
  have hX : dist (.block k x : GHSumCarrier hr X) (.block k ξ) ≤ r := by
    rw [GHSumCarrier.dist_block_same]
    have hdiam : dist x ξ ≤ ghDiam (X k : GHSpace) := by
      rw [ghDiam_def]
      exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ ξ)
    exact hdiam.trans (mem_ghBall_iff.1 (X k).2)
  have h2 := (abs_le.1 hdis_bd).1
  linarith

private lemma exists_unique_block_target (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (k : Fin n) :
    ∃! l : Fin n, ∃ (x : (X k : GHSpace).Rep) (y : (Y l : GHSpace).Rep),
      (.block k x, .block l y) ∈ R := by
  let x₀ : (X k : GHSpace).Rep := Classical.arbitrary _
  obtain ⟨q, hq⟩ := (isMetricCorrespondence_iff.1 hR).1 (.block k x₀)
  obtain ⟨l₀, y₀, rfl⟩ := block_mem_ne_base hR hdis hq
  refine ⟨l₀, ⟨x₀, y₀, hq⟩, ?_⟩
  rintro l₁ ⟨x₁, y₁, h₁⟩
  exact block_same_target hdis h₁ hq

private noncomputable def ghSumBlockFun (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (k : Fin n) : Fin n :=
  (exists_unique_block_target hR hdis k).choose

private lemma ghSumBlockFun_eq_of_mem (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {k l : Fin n} {x : (X k : GHSpace).Rep}
    {y : (Y l : GHSpace).Rep} (hxy : (.block k x, .block l y) ∈ R) :
    ghSumBlockFun hR hdis k = l := by
  have hspec := (exists_unique_block_target hR hdis k).choose_spec
  exact (hspec.2 l ⟨x, y, hxy⟩).symm

/-- The block permutation $\sigma \in S_n$ induced by a correspondence $R$ with
$\mathrm{dis}(R) < 2r$, satisfying $R[X_k] \subseteq Y_{\sigma(k)}$ and
$R^{-1}[Y_k] \subseteq X_{\sigma^{-1}(k)}$. -/
noncomputable def ghSumBlockPerm (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) : Equiv.Perm (Fin n) :=
  let hdis_inv : correspondenceDistortion (relInv R) < 2 * r := by
    simpa only [correspondenceDistortion_relInv] using hdis
  { toFun := ghSumBlockFun hR hdis
    invFun := ghSumBlockFun (IsMetricCorrespondence.relInv hR) hdis_inv
    left_inv := fun k ↦ by
      let x : (X k : GHSpace).Rep := Classical.arbitrary _
      obtain ⟨q, hq⟩ := (isMetricCorrespondence_iff.1 hR).1 (.block k x)
      obtain ⟨l, y, rfl⟩ := block_mem_ne_base hR hdis hq
      rw [ghSumBlockFun_eq_of_mem hR hdis hq]
      exact ghSumBlockFun_eq_of_mem (IsMetricCorrespondence.relInv hR) hdis_inv (mem_relInv.2 hq)
    right_inv := fun l ↦ by
      let y : (Y l : GHSpace).Rep := Classical.arbitrary _
      obtain ⟨p, hp⟩ :=
        (isMetricCorrespondence_iff.1 (IsMetricCorrespondence.relInv hR)).1 (.block l y)
      obtain ⟨k, x, rfl⟩ := block_mem_ne_base (IsMetricCorrespondence.relInv hR) hdis_inv hp
      rw [ghSumBlockFun_eq_of_mem (IsMetricCorrespondence.relInv hR) hdis_inv hp]
      exact ghSumBlockFun_eq_of_mem hR hdis (mem_relInv.1 hp) }

/-- Any pair `(.block k x, .block l y) ∈ R` satisfies `ghSumBlockPerm hR hdis k = l`. -/
theorem ghSumBlockPerm_eq_of_mem (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {k l : Fin n} {x : (X k : GHSpace).Rep}
    {y : (Y l : GHSpace).Rep} (hxy : (.block k x, .block l y) ∈ R) :
    ghSumBlockPerm hR hdis k = l :=
  ghSumBlockFun_eq_of_mem hR hdis hxy

/-- Any pair `(.block k x, .block l y) ∈ R` satisfies `(ghSumBlockPerm hR hdis).symm l = k`. -/
theorem ghSumBlockPerm_symm_eq_of_mem (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {k l : Fin n} {x : (X k : GHSpace).Rep}
    {y : (Y l : GHSpace).Rep} (hxy : (.block k x, .block l y) ∈ R) :
    (ghSumBlockPerm hR hdis).symm l = k := by
  have hk := ghSumBlockPerm_eq_of_mem hR hdis hxy
  rw [← hk, Equiv.symm_apply_apply]

/-- For every `x : (X k).Rep` and `(block k x, q) ∈ R`, `q` lies in block
`ghSumBlockPerm hR hdis k`. -/
theorem exists_block_mem_ghSumBlockPerm (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {k : Fin n} {x : (X k : GHSpace).Rep}
    {q : GHSumCarrier hr Y} (hq : (.block k x, q) ∈ R) :
    ∃ y : (Y (ghSumBlockPerm hR hdis k) : GHSpace).Rep,
      q = .block (ghSumBlockPerm hR hdis k) y := by
  obtain ⟨l, y, rfl⟩ := block_mem_ne_base hR hdis hq
  obtain rfl := (ghSumBlockPerm_eq_of_mem hR hdis hq).symm
  exact ⟨y, rfl⟩

/-- Symmetrically, for every `y : (Y l).Rep` and `(p, block l y) ∈ R`, `p` lies in block
`(ghSumBlockPerm hR hdis).symm l`. -/
theorem exists_block_mem_ghSumBlockPerm_symm (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) {l : Fin n} {y : (Y l : GHSpace).Rep}
    {p : GHSumCarrier hr X} (hp : (p, .block l y) ∈ R) :
    ∃ x : (X ((ghSumBlockPerm hR hdis).symm l) : GHSpace).Rep,
      p = .block ((ghSumBlockPerm hR hdis).symm l) x := by
  have hdis_inv : correspondenceDistortion (relInv R) < 2 * r := by
    simpa only [correspondenceDistortion_relInv] using hdis
  obtain ⟨k, x, rfl⟩ :=
    block_mem_ne_base (IsMetricCorrespondence.relInv hR) hdis_inv (mem_relInv.2 hp)
  obtain rfl := (ghSumBlockPerm_symm_eq_of_mem hR hdis hp).symm
  exact ⟨x, rfl⟩

/-! ### Step 3: Identity Rigidity of `ghSumBlockPerm` -/

/-- For any correspondence `R` with $\mathrm{dis}(R) < 2r$ (and $n \ge 1$), the induced block
permutation `ghSumBlockPerm hR hdis` fixes `0 : Fin n` (corresponding to the first block). -/
theorem ghSumBlockPerm_zero [NeZero n] (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) :
    ghSumBlockPerm hR hdis 0 = 0 := by
  let x₀ : (X 0 : GHSpace).Rep := Classical.arbitrary _
  obtain ⟨q, hq⟩ := (isMetricCorrespondence_iff.1 hR).1 (.block 0 x₀)
  obtain ⟨y₀, rfl⟩ := exists_block_mem_ghSumBlockPerm hR hdis hq
  have hbase : (.base true, .base (ghSumBaseMap hR hdis true)) ∈ R :=
    (mem_ghSumBase_iff hR hdis true _).2 rfl
  have hdis_bd := abs_dist_sub_le_correspondenceDistortion_of_compact hq hbase
  rw [GHSumCarrier.dist_block_base, GHSumCarrier.dist_block_base] at hdis_bd
  have hlt : 5 * r * ((ghSumBlockPerm hR hdis 0 : ℕ) + 1) < 2 * r + 5 * r * (0 + 1) := by
    have h1 := (abs_le.1 hdis_bd).1
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, mul_one] at h1 ⊢
    linarith
  have hle_one : (ghSumBlockPerm hR hdis 0 : ℕ) < 1 := by
    by_contra hge
    push Not at hge
    have hcast : (1 : ℝ) ≤ (ghSumBlockPerm hR hdis 0 : ℕ) := by exact_mod_cast hge
    nlinarith
  exact Fin.ext (Nat.lt_one_iff.1 hle_one)

/-- For any correspondence `R` with $\mathrm{dis}(R) < 2r$ (and $n \ge 1$), the induced block
permutation `ghSumBlockPerm hR hdis` is the identity permutation on `Fin n`. -/
theorem ghSumBlockPerm_eq_one [NeZero n] (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) :
    ghSumBlockPerm hR hdis = 1 := by
  ext k
  change (ghSumBlockPerm hR hdis k : ℕ) = (k : ℕ)
  by_cases hk0 : k = 0
  · subst hk0
    rw [ghSumBlockPerm_zero hR hdis]
  · have hσ0 : ghSumBlockPerm hR hdis 0 = 0 := ghSumBlockPerm_zero hR hdis
    have hσk0 : ghSumBlockPerm hR hdis k ≠ 0 := fun h ↦
      hk0 ((ghSumBlockPerm hR hdis).injective (h.trans hσ0.symm))
    let x₀ : (X 0 : GHSpace).Rep := Classical.arbitrary _
    obtain ⟨q₀, hq₀⟩ := (isMetricCorrespondence_iff.1 hR).1 (.block 0 x₀)
    obtain ⟨y₀, rfl⟩ := exists_block_mem_ghSumBlockPerm hR hdis hq₀
    let xk : (X k : GHSpace).Rep := Classical.arbitrary _
    obtain ⟨qk, hqk⟩ := (isMetricCorrespondence_iff.1 hR).1 (.block k xk)
    obtain ⟨yk, rfl⟩ := exists_block_mem_ghSumBlockPerm hR hdis hqk
    have hσk_ne : ghSumBlockPerm hR hdis k ≠ ghSumBlockPerm hR hdis 0 := by
      rwa [hσ0]
    have hdis_bd := abs_dist_sub_le_correspondenceDistortion_of_compact hqk hq₀
    dsimp only at hdis_bd
    rw [GHSumCarrier.dist_block_ne hk0, GHSumCarrier.dist_block_ne hσk_ne, hσ0] at hdis_bd
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, sub_zero] at hdis_bd
    have hk_nn : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have hσk_nn : (0 : ℝ) ≤ (ghSumBlockPerm hR hdis k : ℕ) := Nat.cast_nonneg _
    rw [abs_of_nonneg hk_nn, abs_of_nonneg hσk_nn] at hdis_bd
    have hdiff : |((ghSumBlockPerm hR hdis k : ℕ) : ℝ) - (k : ℕ)| < 1 := by
      have habs : 5 * r * |((ghSumBlockPerm hR hdis k : ℕ) : ℝ) - (k : ℕ)| < 2 * r := by
        calc
          5 * r * |((ghSumBlockPerm hR hdis k : ℕ) : ℝ) - (k : ℕ)|
              = |5 * r * (k : ℕ) - 5 * r * (ghSumBlockPerm hR hdis k : ℕ)| := by
                rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (mul_pos (by norm_num) hr)]
          _ ≤ correspondenceDistortion R := hdis_bd
          _ < 2 * r := hdis
      nlinarith
    have hlt : |((ghSumBlockPerm hR hdis k : ℕ) : ℤ) - (k : ℕ)| < 1 := by exact_mod_cast hdiff
    rcases abs_lt.1 hlt with ⟨hlo, hhi⟩
    omega

/-! ### Step 4: Block Correspondence Slices and Theorem 1.3 -/

/-- The slice of a correspondence `R` on block `k : Fin n`:
$R_k = \{(x, y) \in X_k \times Y_k \mid (\mathrm{block}\ k\ x, \mathrm{block}\ k\ y) \in R\}$. -/
def ghSumBlockSlice (R : Set (GHSumCarrier hr X × GHSumCarrier hr Y)) (k : Fin n) :
    Set ((X k : GHSpace).Rep × (Y k : GHSpace).Rep) :=
  {p | (.block k p.1, .block k p.2) ∈ R}

/-- Definitional characterization of membership in `GromovHausdorff.ghSumBlockSlice`. -/
@[simp, grind =]
lemma mem_ghSumBlockSlice_iff (R : Set (GHSumCarrier hr X × GHSumCarrier hr Y)) (k : Fin n)
    (p : (X k : GHSpace).Rep × (Y k : GHSpace).Rep) :
    p ∈ ghSumBlockSlice R k ↔ (.block k p.1, .block k p.2) ∈ R := by
  rfl

/-- For any correspondence `R` with $\mathrm{dis}(R) < 2r$, every block slice `ghSumBlockSlice R k`
is a metric correspondence between $X_k$ and $Y_k$. -/
theorem isMetricCorrespondence_ghSumBlockSlice [NeZero n] (hR : IsMetricCorrespondence R)
    (hdis : correspondenceDistortion R < 2 * r) (k : Fin n) :
    IsMetricCorrespondence (ghSumBlockSlice R k) := by
  have hperm := ghSumBlockPerm_eq_one hR hdis
  refine isMetricCorrespondence_iff.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨q, hq⟩ := (isMetricCorrespondence_iff.1 hR).1 (.block k x)
    obtain ⟨l, y, rfl⟩ := block_mem_ne_base hR hdis hq
    have hl : l = k := by
      rw [← ghSumBlockPerm_eq_of_mem hR hdis hq, hperm, Equiv.Perm.one_apply]
    subst hl
    exact ⟨y, (mem_ghSumBlockSlice_iff R _ (x, y)).2 hq⟩
  · obtain ⟨p, hp⟩ := (isMetricCorrespondence_iff.1 hR).2 (.block k y)
    have hdis_inv : correspondenceDistortion (relInv R) < 2 * r := by
      simpa only [correspondenceDistortion_relInv] using hdis
    obtain ⟨l, x, rfl⟩ :=
      block_mem_ne_base (IsMetricCorrespondence.relInv hR) hdis_inv (mem_relInv.2 hp)
    have hl : l = k := by
      rw [← ghSumBlockPerm_symm_eq_of_mem hR hdis hp, hperm]
      rfl
    subst hl
    exact ⟨x, (mem_ghSumBlockSlice_iff R _ (x, y)).2 hp⟩

/-- Every block slice `ghSumBlockSlice R k` has distortion at most `correspondenceDistortion R`. -/
theorem correspondenceDistortion_ghSumBlockSlice_le
    (R : Set (GHSumCarrier hr X × GHSumCarrier hr Y)) (k : Fin n) :
    correspondenceDistortion (ghSumBlockSlice R k) ≤ correspondenceDistortion R := by
  refine correspondenceDistortion_le_of_compact (correspondenceDistortion_nonneg R)
    fun p hp q hq ↦ ?_
  have hp' : (.block k p.1, .block k p.2) ∈ R := (mem_ghSumBlockSlice_iff R k p).1 hp
  have hq' : (.block k q.1, .block k q.2) ∈ R := (mem_ghSumBlockSlice_iff R k q).1 hq
  have hbd := abs_dist_sub_le_correspondenceDistortion_of_compact hp' hq'
  simpa only [GHSumCarrier.dist_block_same] using hbd

/-- Lower bound for `GromovHausdorff.ghSum`:
$\mathrm{dist}(X, Y) \le \mathrm{dist}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y))$. -/
theorem dist_le_dist_ghSum {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n]
    (X Y : Fin n → ghBall r) :
    dist X Y ≤ dist (ghSum hr X) (ghSum hr Y) := by
  by_contra hlt
  push Not at hlt
  have hXY_le : dist X Y ≤ r := by
    rw [dist_pi_le_iff hr.le]
    intro k
    rw [Subtype.dist_eq, dist_ghDist]
    have hd1 : ghDist (X k : GHSpace).Rep (Y k : GHSpace).Rep ≤
        max (diam (univ : Set (X k : GHSpace).Rep))
          (diam (univ : Set (Y k : GHSpace).Rep)) :=
      ghDist_le_max_diam
    have hx : diam (univ : Set (X k : GHSpace).Rep) ≤ r := by
      simpa only [ghDiam_def] using mem_ghBall_iff.1 (X k).2
    have hy : diam (univ : Set (Y k : GHSpace).Rep) ≤ r := by
      simpa only [ghDiam_def] using mem_ghBall_iff.1 (Y k).2
    exact hd1.trans (max_le hx hy)
  have hgh_lt : ghDist (GHSumCarrier hr X) (GHSumCarrier hr Y) < dist X Y := by
    simpa only [ghSum_def, ghDist] using hlt
  obtain ⟨R, hR, hdis⟩ := exists_isMetricCorrespondence_correspondenceDistortion_lt hgh_lt
  have hdis_r : correspondenceDistortion R < 2 * r := by linarith
  have hk_lt : ∀ k : Fin n, dist (X k) (Y k) < dist X Y := fun k ↦ by
    have hslice := isMetricCorrespondence_ghSumBlockSlice hR hdis_r k
    have hle1 : ghDist (X k : GHSpace).Rep (Y k : GHSpace).Rep ≤
        correspondenceDistortion (ghSumBlockSlice R k) / 2 :=
      ghDist_le_half_correspondenceDistortion hslice
    have hle2 := correspondenceDistortion_ghSumBlockSlice_le R k
    rw [Subtype.dist_eq, dist_ghDist]
    linarith
  have hmax : dist X Y < dist X Y := by
    have hpos : 0 < dist X Y := lt_of_le_of_lt dist_nonneg hlt
    exact (dist_pi_lt_iff hpos).2 hk_lt
  exact lt_irrefl _ hmax

end RigiditySteps

/-! ### Theorem 1.3: $\mathfrak{S}_{r,n} : (\mathcal{M}_{\le r})^n \to \mathcal{B}(5rn)$ -/

section IsometricEmbedding

/-- Exact distance identity for $\mathfrak{S}_{r,n}$:
$\mathrm{dist}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y)) = \mathrm{dist}(X, Y)$. -/
theorem dist_ghSum_eq {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] (X Y : Fin n → ghBall r) :
    dist (ghSum hr X) (ghSum hr Y) = dist X Y :=
  le_antisymm (dist_ghSum_le hr X Y) (dist_le_dist_ghSum hr X Y)

/-- Explicit maximum formula for the Gromov–Hausdorff distance between glued spaces:
$d_{\mathrm{GH}}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y)) =
\max_{k \in \mathrm{Fin}\ n} d_{\mathrm{GH}}(X_k, Y_k)$. -/
theorem dist_ghSum_eq_sup {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] (X Y : Fin n → ghBall r) :
    dist (ghSum hr X) (ghSum hr Y) =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dist (X k : GHSpace) (Y k : GHSpace) := by
  rw [dist_ghSum_eq hr X Y]
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun k ↦ dist (X k : GHSpace) (Y k : GHSpace) :=
      Finset.le_sup'_of_le (fun k ↦ dist (X k : GHSpace) (Y k : GHSpace))
        (Finset.mem_univ (0 : Fin n)) dist_nonneg
    rw [dist_pi_le_iff hnn]
    intro k
    exact Finset.le_sup' (fun k ↦ dist (X k : GHSpace) (Y k : GHSpace)) (Finset.mem_univ k)
  · rw [Finset.sup'_le_iff]
    intro k _
    exact dist_le_pi_dist X Y k

/-- The map `GromovHausdorff.ghSum hr` is an isometric embedding from $(\mathcal{M}_{\le r})^n$
into `GHSpace`. -/
theorem isometry_ghSum {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] :
    Isometry (ghSum hr (n := n)) :=
  Isometry.of_dist_eq fun X Y ↦ dist_ghSum_eq hr X Y

/-- For every $r > 0$ and $n \ge 1$, the map
$\mathfrak{S}_{r,n} : (\mathcal{M}_{\le r})^n \to \mathcal{B}(5rn)$ (`ghSumSphere hr`) is an
isometric embedding of the $\ell^\infty$ power $(\mathcal{M}_{\le r})^n$ into the diameter sphere
$\mathcal{B}(5rn)$. -/
theorem isometry_ghSumSphere {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] :
    Isometry (ghSumSphere hr (n := n)) :=
  Isometry.of_dist_eq fun X Y ↦ by
    rw [Subtype.dist_eq, coe_ghSumSphere, coe_ghSumSphere, dist_ghSum_eq hr X Y]

/-- Isometric embedding of `PiLp ⊤ (fun _ : Fin n ↦ ghBall r)` into the diameter sphere
$\mathcal{B}(5rn)$ via `GromovHausdorff.ghSumSphere`. -/
theorem isometry_ghSumSphere_piLp {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] :
    Isometry (fun X : PiLp ⊤ (fun _ : Fin n ↦ ghBall r) ↦ ghSumSphere hr (WithLp.ofLp X)) :=
  (isometry_ghSumSphere hr).comp (PiLp.isometry_ofLp_infty _)

/-- For every $r > 0$ and $n \in \mathbb{N}$, the $\ell^\infty$ power $(\mathcal{M}_{\le r})^n$
embeds isometrically into the diameter sphere $\mathcal{B}(5rn)$. -/
theorem exists_isometry_power_ghBall_to_ghSphere {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ Φ : (Fin n → ghBall r) → ghSphere (5 * r * n), Isometry Φ := by
  cases n with
  | zero =>
    have h0 : toGHSpace Unit ∈ ghSphere (5 * r * (0 : ℕ)) := by
      rw [mem_ghSphere_iff, ghDiam_toGHSpace, diam_subsingleton subsingleton_univ]
      simp
    refine ⟨fun _ ↦ ⟨toGHSpace Unit, h0⟩, Isometry.of_dist_eq fun X Y ↦ ?_⟩
    have hXY : X = Y := Subsingleton.elim X Y
    subst hXY
    simp
  | succ m =>
    exact ⟨ghSumSphere hr, isometry_ghSumSphere hr⟩

end IsometricEmbedding

end Papers.arxiv_2502_19746

end
