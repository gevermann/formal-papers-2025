module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.RootMonoid
public import Papers.arxiv_2510_16638.Idempotents
public import Papers.arxiv_2510_16638.DemazureOrbits

import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Idempotent Closures and One-Parameter Subgroup Actions

Formalization of Section 8.2 of Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), using standard Lean axioms: the repaired unipotent subgroup $H_\gamma$ and
Lemmas 8.2–8.8, Theorem 8.1 describing $\overline{E_\gamma}$, and counterexamples witnessing the
three Section 8 discrepancies and their sharp repairs.
-/

public section

open TauCeti.Toric
open PointedCone (hull subset_hull ofSubmodule)
open ToricRay (faceEmbedding)

namespace Papers.arxiv_2510_16638

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

section Section82Defs
/-- Unique-perp-root condition on a face $\gamma \preceq \sigma$: for every ray
$\rho \in \mathrm{Ray}(\tau)$ with $p_\rho \notin \gamma$, exactly one of $e_1^{(\rho)}$,
$e_2^{(\rho)}$ lies in $\gamma^\perp$. -/
def HasUniquePerpRoot (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) (e₁ e₂ : ToricRay τ → (N →+ ℤ)) (γ : PointedCone ℝ V) : Prop :=
  ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
    (MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) ∨
      (¬ MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ))
/-- Definitional unfolding of `HasUniquePerpRoot`. -/
theorem hasUniquePerpRoot_iff (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) (e₁ e₂ : ToricRay τ → (N →+ ℤ))
    (γ : PointedCone ℝ V) :
    HasUniquePerpRoot hi hσ hτ e₁ e₂ γ ↔
      ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
        (MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) ∨
          (¬ MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ)) := by rfl
variable {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ}
  {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}
/-- Under `HasUniquePerpRoot`, at least one of $e_1^{(\rho)}$ or $e_2^{(\rho)}$ lies in
$\gamma^\perp$. -/
theorem HasUniquePerpRoot.mem_or (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) (ρ : ToricRay τ)
    (hρ : RayNotInFace hi hσ hτ γ ρ) :
    MemConePerp hi γ (e₁ ρ) ∨ MemConePerp hi γ (e₂ ρ) := (huniq ρ hρ).imp And.left And.right
/-- The unique Demazure root in $\{e_1^{(\rho)}, e_2^{(\rho)}\}$ lying in $\gamma^\perp$ for
$\rho \in \mathrm{Ray}(\tau)$ with $p_\rho \notin \gamma$ (repaired from Section 8). -/
noncomputable def gammaPerpRoot (_hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (_huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) (ρ : ToricRay τ) : N →+ ℤ := by
  classical exact if MemConePerp hi γ (e₁ ρ) then e₁ ρ else e₂ ρ
/-- The chosen root `gammaPerpRoot` is a Demazure root associated to $\rho$. -/
theorem gammaPerpRoot_isDemazureRoot (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) (ρ : ToricRay τ) :
    IsDemazureRoot hi hσ (ToricRay.faceEmbedding hτ ρ) (gammaPerpRoot hcomp huniq ρ) := by
  classical
  dsimp only [gammaPerpRoot]; split_ifs
  exacts [hcomp.isDemazureRoot_fst ρ, hcomp.isDemazureRoot_snd ρ]
/-- For $p_\rho \notin \gamma$, the chosen root `gammaPerpRoot` lies in $\gamma^\perp$. -/
theorem gammaPerpRoot_memConePerp (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) {ρ : ToricRay τ}
    (hρ : RayNotInFace hi hσ hτ γ ρ) :
    MemConePerp hi γ (gammaPerpRoot hcomp huniq ρ) := by
  classical
  dsimp only [gammaPerpRoot]; rcases huniq ρ hρ with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> simp [*]
/-- The permutation of $X_\sigma(K)$ given by the Demazure root action $H_e(t)$. -/
noncomputable def demazureActPerm {K : Type*} [CommRing K] (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (t : K) :
    Equiv.Perm (ToricPoint K hi σ) where
  toFun := demazureActPoint hσ ρ he t
  invFun := demazureActPoint hσ ρ he (-t)
  left_inv _ := by rw [← demazureActPoint_add, add_neg_cancel, demazureActPoint_zero]
  right_inv _ := by rw [← demazureActPoint_add, neg_add_cancel, demazureActPoint_zero]
/-- Evaluation of `demazureActPerm` on a toric point. -/
@[simp] theorem demazureActPerm_apply {K : Type*} [CommRing K] (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (t : K) (x : ToricPoint K hi σ) :
    demazureActPerm hσ ρ he t x = demazureActPoint hσ ρ he t x := by rfl
/-- Inverse of `demazureActPerm`. -/
@[simp] theorem demazureActPerm_symm {K : Type*} [CommRing K] (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (t : K) :
    (demazureActPerm hσ ρ he t)⁻¹ = demazureActPerm hσ ρ he (-t) := by ext x; rfl
/-- The repaired unipotent subgroup $H_\gamma = \langle H_{e^{(\rho)}} \mid \rho \in
\mathrm{Ray}(\tau),\; p_\rho \notin \gamma \rangle \subseteq \mathrm{Perm}(X_\sigma(K))$,
generated by the Demazure root subgroups whose roots lie in $\gamma^\perp$. -/
noncomputable def unipotentSubgroupGamma (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    Subgroup (Equiv.Perm (ToricPoint K hi σ)) :=
  Subgroup.closure {g | ∃ (ρ : ToricRay τ) (_ : RayNotInFace hi hσ hτ γ ρ) (t : K),
    g = demazureActPerm hσ (ToricRay.faceEmbedding hτ ρ)
      (gammaPerpRoot_isDemazureRoot hcomp huniq ρ) t}
/-- Definitional unfolding of `unipotentSubgroupGamma`. -/
theorem unipotentSubgroupGamma_def (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    unipotentSubgroupGamma K hcomp huniq = Subgroup.closure
      {g | ∃ (ρ : ToricRay τ) (_ : RayNotInFace hi hσ hτ γ ρ) (t : K),
        g = demazureActPerm hσ (ToricRay.faceEmbedding hτ ρ)
          (gammaPerpRoot_isDemazureRoot hcomp huniq ρ) t} := by rfl
/-- The orbit $H_\gamma \cdot x \subseteq X_\sigma(K)$ under `unipotentSubgroupGamma`. -/
def unipotentGammaOrbit (K : Type*) [CommRing K] (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) (x : ToricPoint K hi σ) :
    Set (ToricPoint K hi σ) := {y | ∃ g ∈ unipotentSubgroupGamma K hcomp huniq, y = g x}
/-- Definitional unfolding of `unipotentGammaOrbit`. -/
theorem unipotentGammaOrbit_def (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ)
    (x : ToricPoint K hi σ) :
    unipotentGammaOrbit K hcomp huniq x =
      {y | ∃ g ∈ unipotentSubgroupGamma K hcomp huniq, y = g x} := by rfl
/-- Membership characterization of `unipotentGammaOrbit`. -/
@[simp] theorem mem_unipotentGammaOrbit_iff {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ)
    {x y : ToricPoint K hi σ} :
    y ∈ unipotentGammaOrbit K hcomp huniq x ↔
      ∃ g ∈ unipotentSubgroupGamma K hcomp huniq, y = g x := by rfl
/-- The conjugation subtorus $T_{\mathrm{conj}} = \{ \prod_\rho R_{p_\rho}(t(e_2^{(\rho)} -
e_1^{(\rho)})) \mid t \in \mathrm{Hom}(M(\tau), K^\times) \} \subseteq R_\tau$. -/
noncomputable def conjSubtorus (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    Subgroup (LatticeTorus K N) :=
  MonoidHom.range
    { toFun := fun t : Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ =>
        ∏ ρ : ToricRay τ, oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)
          (t (Multiplicative.ofAdd (rootCharDiff hcomp ρ)))
      map_one' := by simp
      map_mul' := fun _ _ => by simp [map_mul, Finset.prod_mul_distrib] }
/-- Definitional unfolding of `conjSubtorus`. -/
theorem conjSubtorus_def (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (conjSubtorus K hcomp : Set (LatticeTorus K N)) =
      {g | ∃ t : Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ,
        ∏ ρ : ToricRay τ, oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)
          (t (Multiplicative.ofAdd (rootCharDiff hcomp ρ))) = g} := by rfl
end Section82Defs

section Section82Lemmas
variable {hi : IsIntegralLattice i} {σ τ γ β : PointedCone ℝ V} {hσ : IsToricCone i σ}
  {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}

private lemma demazure_self {ρ : ToricRay σ} {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) : e (primitiveGenerator hi hσ ρ) = -1 :=
  ((isDemazureRoot_iff hi hσ ρ e).mp he).1

private lemma memConePerp_apply {e : N →+ ℤ} (hperp : MemConePerp hi γ e) {y : V}
    (hy : y ∈ γ) : hi.realCharacter e y = 0 :=
  (memConePerp_iff hi γ e).mp hperp y hy

private lemma dualSemigroup_eval_nonneg (hσ : IsToricCone i σ) (u : dualSemigroup hi σ)
    (ρ : ToricRay σ) : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
  (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ

private lemma eval_eq_zero_of_mem_perp {u : dualSemigroup hi σ}
    (hu : u ∈ dualSemigroupPerp hi σ γ) {p : N} (hp : i p ∈ γ) : u.1 p = 0 := by
  have h0 := mem_dualSemigroupPerp_iff.mp hu _ hp
  rw [hi.realCharacter_apply] at h0
  exact_mod_cast h0

private lemma torusOrbit_eq_zero_of_notMem {K : Type*} [CommRing K] {x : ToricPoint K hi σ}
    (hx : x ∈ torusOrbit K hi σ γ) {u : dualSemigroup hi σ}
    (hu : u ∉ dualSemigroupPerp hi σ γ) : x (charMonomial K u) = 0 :=
  by_contra fun hne => hu ((mem_torusOrbit_iff.mp hx u).mpr hne)

private lemma demazureShift_notMem_perp {ρ : ToricRay σ} {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (hperp : MemConePerp hi γ e) {u : dualSemigroup hi σ}
    (hu : u ∉ dualSemigroupPerp hi σ γ) {m : ℕ}
    (hm : m ≤ (u.1 (primitiveGenerator hi hσ ρ)).toNat) :
    demazureShift he u m ∉ dualSemigroupPerp hi σ γ :=
  fun hmem => hu <| mem_dualSemigroupPerp_iff.mpr fun y hy => by
    have hu0 := dualSemigroup_eval_nonneg hσ u ρ
    have h0 := mem_dualSemigroupPerp_iff.mp hmem y hy
    rw [demazureShift_coe he u (by omega), map_add, LinearMap.add_apply, map_nsmul,
      LinearMap.smul_apply, memConePerp_apply hperp hy, smul_zero, add_zero] at h0
    exact h0

private lemma unipotentSubgroupGamma_preserves {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ)
    {P : ToricPoint K hi σ → Prop}
    (hgen : ∀ (ρ : ToricRay τ) (_ : RayNotInFace hi hσ hτ γ ρ) (t : K) (x : ToricPoint K hi σ),
      P x → P (demazureActPoint hσ (faceEmbedding hτ ρ)
        (gammaPerpRoot_isDemazureRoot hcomp huniq ρ) t x))
    {g : Equiv.Perm (ToricPoint K hi σ)} (hg : g ∈ unipotentSubgroupGamma K hcomp huniq) :
    ∀ x, P x → P (g x) :=
  (Subgroup.closure_induction (p := fun g _ => (∀ x, P x → P (g x)) ∧ (∀ x, P x → P (g⁻¹ x)))
    (fun _ hg' => by rcases hg' with ⟨ρ, hρ, t, rfl⟩; exact ⟨hgen ρ hρ t, fun x hx => by
      rw [demazureActPerm_symm]; exact hgen ρ hρ (-t) x hx⟩) ⟨fun _ => id, fun _ => id⟩
    (fun _ _ _ _ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ =>
      ⟨fun _ hx => h₁ _ (h₂ _ hx), fun _ hx => by rw [mul_inv_rev]; exact h₂' _ (h₁' _ hx)⟩)
    (fun _ _ ⟨h₁, h₂⟩ => ⟨h₂, by simpa using h₁⟩) hg).1
private lemma memConePerp_mono {e : N →+ ℤ} (hle : γ ≤ β) (hperp : MemConePerp hi β e) :
    MemConePerp hi γ e := (memConePerp_iff hi γ e).mpr fun _ hy => memConePerp_apply hperp (hle hy)
private lemma memConePerp_sup_hull_iff (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    (S : Finset (ToricRay τ)) (e : N →+ ℤ)
    (heS : ∀ q ∈ S, e (primitiveGenerator hi (hσ.of_isFaceOf hτ) q) = 0) :
    MemConePerp hi (γ ⊔ hull ℝ (i '' ((fun q => primitiveGenerator hi (hσ.of_isFaceOf hτ) q) ''
      (S : Set (ToricRay τ))))) e ↔ MemConePerp hi γ e :=
  ⟨memConePerp_mono le_sup_left, fun hγe => (memConePerp_iff ..).mpr fun y hy => by
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [map_add, memConePerp_apply hγe hy₁, zero_add]
    exact (show _ ≤ ofSubmodule (LinearMap.ker (hi.realCharacter e)) by
      rw [hull, Submodule.span_le]; rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      simp [LinearMap.mem_ker, hi.realCharacter_apply, heS q hq]) hy₂⟩
private lemma hasUniquePerpRoot_sup_hull (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) (S : Finset (ToricRay τ)) :
    HasUniquePerpRoot hi hσ hτ e₁ e₂ (γ ⊔ hull ℝ
      (i '' ((fun q => primitiveGenerator hi (hσ.of_isFaceOf hτ) q) ''
        (S : Set (ToricRay τ))))) := fun r hr => by
  rw [rayNotInFace_iff] at hr
  have hrS : ∀ q ∈ S, q ≠ r := fun q hq heq =>
    hr (heq ▸ Submodule.mem_sup_right (subset_hull ⟨_, ⟨q, hq, rfl⟩, rfl⟩))
  rw [memConePerp_sup_hull_iff hσ hτ S (e₁ r) (fun q hq => hcomp.pairing_fst_ne r q (hrS q hq)),
    memConePerp_sup_hull_iff hσ hτ S (e₂ r) (fun q hq => hcomp.pairing_snd_ne r q (hrS q hq))]
  exact huniq r ((rayNotInFace_iff ..).mpr fun h => hr (Submodule.mem_sup_left h))
private lemma gammaPerpRoot_eval_ray_ne (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) {ρ r : ToricRay τ} (hne : r ≠ ρ) :
    gammaPerpRoot hcomp huniq ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) r) = 0 := by
  classical
  dsimp only [gammaPerpRoot]; split_ifs
  exacts [hcomp.pairing_fst_ne ρ r hne, hcomp.pairing_snd_ne ρ r hne]
private lemma demazureActPoint_mem_torusOrbitClosure_of_perp {K : Type*} [CommRing K]
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (hγ : γ.IsFaceOf σ) (hperp : MemConePerp hi γ e) {x : ToricPoint K hi σ}
    (hx : x ∈ torusOrbitClosure K hi σ γ) (t : K) :
    demazureActPoint hσ ρ he t x ∈ torusOrbitClosure K hi σ γ :=
  (mem_torusOrbitClosure_iff hγ.le).mpr fun u hu => by
    rw [demazureActPoint_charMonomial]
    exact Finset.sum_eq_zero fun m hm => mul_eq_zero_of_right _
      ((mem_torusOrbitClosure_iff hγ.le).mp hx _
        (demazureShift_notMem_perp he hperp hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
private lemma demazureActPoint_charMonomial_eq_of_perp_tau_sup {K : Type*} [CommRing K]
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) (ρ : ToricRay τ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ (faceEmbedding hτ ρ) e) (t : K) (x : ToricPoint K hi σ)
    {u : dualSemigroup hi σ} (hu : u ∈ dualSemigroupPerp hi σ (τ ⊔ β)) :
    demazureActPoint hσ (faceEmbedding hτ ρ) he t x (charMonomial K u) = x (charMonomial K u) := by
  rw [demazureActPoint_charMonomial, eval_eq_zero_of_mem_perp hu (Submodule.mem_sup_left <| by
    rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]
    exact ρ.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ))]; simp
private lemma distinguishedPoint_mem_orbitIdempotents {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    distinguishedPoint K hi σ γ hγ.le ∈ orbitIdempotents K hcomp γ := by
  rw [theorem_7_1_part3 hcomp hγ huniq]
  exact ⟨distinguishedPoint_mem_torusOrbit hγ.le, fun _ hu =>
    distinguishedPoint_charMonomial_of_mem hγ.le
      ((IsLatticeRational.le_iff_dualSemigroupPerp_le hi hσ.rational hγ
        (lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ))).mp
          le_sup_right hu)⟩
private lemma tau_le_of_missingRays_card_zero [Fintype (ToricRay τ)]
    [DecidablePred (RayNotInFace hi hσ hτ β)]
    (hcard : (Finset.univ.filter (fun ρ : ToricRay τ => RayNotInFace hi hσ hτ β ρ)).card = 0) :
    τ ≤ β := le_trans ((hσ.of_isFaceOf hτ).hull_primitiveGenerator hi).ge <| by
  rw [hull, Submodule.span_le]; rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩; by_contra hnot
  exact Finset.notMem_empty ρ <| Finset.card_eq_zero.mp hcard ▸
    Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, (rayNotInFace_iff ..).mpr hnot⟩
private lemma card_missingRays_sup_lt [Fintype (ToricRay τ)] (ρ : ToricRay τ)
    (hρ : RayNotInFace hi hσ hτ β ρ) [DecidablePred (RayNotInFace hi hσ hτ β)]
    [DecidablePred (RayNotInFace hi hσ hτ
      (β ⊔ hull ℝ {i (primitiveGenerator hi hσ (faceEmbedding hτ ρ))}))] :
    (Finset.univ.filter (fun r : ToricRay τ => RayNotInFace hi hσ hτ
      (β ⊔ hull ℝ {i (primitiveGenerator hi hσ (faceEmbedding hτ ρ))}) r)).card <
      (Finset.univ.filter (fun r : ToricRay τ => RayNotInFace hi hσ hτ β r)).card :=
  Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, (rayNotInFace_iff ..).mpr fun h =>
      (rayNotInFace_iff ..).mp (Finset.mem_filter.mp hr).2 (Submodule.mem_sup_left h)⟩, fun heq =>
      (rayNotInFace_iff ..).mp (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ ρ, hρ⟩)).2 (primitiveGenerator_faceEmbedding hi hσ hτ ρ ▸
          Submodule.mem_sup_right (subset_hull rfl))⟩

/-- Lemma 8.2 (`\label{invar}`, one-parameter form): the sets of all root idempotents and of
orbit idempotents $E_\gamma$ are invariant under every $R_\rho$ ($\rho \in \mathrm{Ray}(\tau)$). -/
theorem lemma_8_2_idempotents_invariant_oneParam {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (ρ : ToricRay τ) (a : Kˣ) {x : ToricPoint K hi σ} (hx : x ∈ rootIdempotents K hcomp) :
    torusActPoint (oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a) x ∈
      rootIdempotents K hcomp := by
  classical
  rw [mem_rootIdempotents_iff, isRootIdempotent_iff] at hx ⊢; intro u
  rw [rootMulVal_def, torusActPoint_charMonomial, oneParamSubgroup_apply, ← hx u, rootMulVal_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [torusActPoint_charMonomial, torusActPoint_charMonomial, oneParamSubgroup_apply,
    oneParamSubgroup_apply]
  set p := primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ
  have hu0 : 0 ≤ u.1 p := by
    dsimp only [p]
    rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
    exact dualSemigroup_eval_nonneg hσ u (faceEmbedding hτ ρ)
  have hle : c ρ ≤ (u.1 p).toNat := mem_rootIndexBox_iff.mp hc ρ
  have heval : ∀ (f : ToricRay τ → ℕ) (g : ToricRay τ → (N →+ ℤ)),
      (∑ r : ToricRay τ, f r • g r) p = ∑ r : ToricRay τ, (f r : ℤ) * g r p := fun f g => by
    change AddMonoidHom.eval p (∑ r : ToricRay τ, f r • g r) = _; rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [AddMonoidHom.smul_apply]
  have hsnd : (rootShiftSnd hcomp u c).1 p = u.1 p - (c ρ : ℤ) := by
    rw [rootShiftSnd_coe hcomp hc, AddMonoidHom.add_apply, heval, Finset.sum_eq_single ρ
      (fun r _ hne => by rw [hcomp.pairing_snd_ne r ρ hne.symm, mul_zero])
      (fun h => absurd (Finset.mem_univ ρ) h), hcomp.pairing_snd_self ρ]; ring
  have hfst : (rootShiftFstCompl hcomp u c).1 p = (c ρ : ℤ) := by
    rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply, heval, Finset.sum_eq_single ρ
      (fun r _ hne => by rw [hcomp.pairing_fst_ne r ρ hne.symm, mul_zero])
      (fun h => absurd (Finset.mem_univ ρ) h), hcomp.pairing_fst_self ρ]; dsimp only [p] at *; omega
  rw [show ((a ^ (u.1 p) : Kˣ) : K) = ((a ^ (rootShiftSnd hcomp u c).1 p : Kˣ) : K) *
      ((a ^ (rootShiftFstCompl hcomp u c).1 p : Kˣ) : K) by
    rw [← Units.val_mul, ← zpow_add, hsnd, hfst, sub_add_cancel]]; ring

/-- Lemma 8.2 (`\label{invar}`, subtorus form): both `rootIdempotents` and `orbitIdempotents` are
invariant under the face subtorus $R_\tau = \langle R_\rho \mid \rho \in \mathrm{Ray}(\tau)
\rangle$. -/
theorem lemma_8_2_idempotents_invariant_faceSubtorus {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    {t : LatticeTorus K N} (ht : t ∈ faceSubtorus K hi hσ hτ) :
    (∀ x ∈ rootIdempotents K hcomp, torusActPoint t x ∈ rootIdempotents K hcomp) ∧
      ∀ (γ : PointedCone ℝ V) (x : ToricPoint K hi σ),
        x ∈ orbitIdempotents K hcomp γ → torusActPoint t x ∈ orbitIdempotents K hcomp γ := by
  rw [faceSubtorus_def] at ht
  have hroot : ∀ x ∈ rootIdempotents K hcomp, torusActPoint t x ∈ rootIdempotents K hcomp :=
    (Subgroup.closure_induction
      (p := fun t _ => (∀ x ∈ rootIdempotents K hcomp, torusActPoint t x ∈ rootIdempotents K hcomp)
        ∧ (∀ x ∈ rootIdempotents K hcomp, torusActPoint t⁻¹ x ∈ rootIdempotents K hcomp))
      (fun _ ht' => by
        rcases ht' with ⟨ρ, a, rfl⟩
        exact ⟨fun _ => lemma_8_2_idempotents_invariant_oneParam hcomp ρ a, fun _ hx => by
          rw [show (oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a)⁻¹ =
            oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a⁻¹ by
              ext u; simp [oneParamSubgroup_apply]]
          exact lemma_8_2_idempotents_invariant_oneParam hcomp ρ a⁻¹ hx⟩)
      ⟨fun _ hx => by simpa using hx, fun _ hx => by simpa using hx⟩
      (fun t₁ t₂ _ _ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ =>
        ⟨fun _ hx => by rw [torusActPoint_mul]; exact h₁ _ (h₂ _ hx), fun _ hx => by
          rw [show (t₁ * t₂)⁻¹ = t₂⁻¹ * t₁⁻¹ by ext u; simp [mul_comm], torusActPoint_mul]
          exact h₂' _ (h₁' _ hx)⟩)
      (fun t₁ _ ⟨h₁, h₂⟩ => ⟨h₂, (show t₁⁻¹⁻¹ = t₁ by ext u; simp) ▸ h₁⟩) ht).1
  exact ⟨hroot, fun γ x hx => (mem_orbitIdempotents_iff hcomp).mpr
    ⟨(torusActPoint_mem_torusOrbit_iff t).mpr ((mem_orbitIdempotents_iff hcomp).mp hx).1,
      (mem_rootIdempotents_iff hcomp).mp (hroot x
        ((mem_rootIdempotents_iff hcomp).mpr ((mem_orbitIdempotents_iff hcomp).mp hx).2))⟩⟩

/-- Lemma 8.3 (`\label{st:h-idem}`, sharp repair): the intersection
`rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ` is invariant under every root subgroup
$H_{e^{(\rho)}}$ ($\rho \in \mathrm{Ray}(\tau)$, $p_\rho \notin \gamma$,
$e^{(\rho)} \in \gamma^\perp$) and hence under the repaired unipotent group $H_\gamma$. -/
theorem lemma_8_3_idempotents_inter_orbitClosure_invariant {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    (∀ (ρ : ToricRay τ) (_ : RayNotInFace hi hσ hτ γ ρ) (t : K) (x : ToricPoint K hi σ),
      x ∈ rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ →
        demazureActPoint hσ (faceEmbedding hτ ρ)
          (gammaPerpRoot_isDemazureRoot hcomp huniq ρ) t x ∈
            rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ) ∧
    (∀ g ∈ unipotentSubgroupGamma K hcomp huniq, ∀ x,
      x ∈ rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ →
        g x ∈ rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ) := by
  have hgen : ∀ (ρ : ToricRay τ) (_ : RayNotInFace hi hσ hτ γ ρ) (t : K) (x : ToricPoint K hi σ),
      x ∈ rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ →
        demazureActPoint hσ (faceEmbedding hτ ρ)
          (gammaPerpRoot_isDemazureRoot hcomp huniq ρ) t x ∈
            rootIdempotents K hcomp ∩ torusOrbitClosure K hi σ γ := by
    intro ρ hρ t x ⟨hx_id, hx_cl⟩
    set ρ' := faceEmbedding hτ ρ; set e := gammaPerpRoot hcomp huniq ρ
    have he := gammaPerpRoot_isDemazureRoot hcomp huniq ρ
    set y := demazureActPoint hσ ρ' he t x
    have hy_cl := demazureActPoint_mem_torusOrbitClosure_of_perp hσ ρ' he hγ
      (gammaPerpRoot_memConePerp hcomp huniq hρ) hx_cl t
    refine ⟨?_, hy_cl⟩
    by_cases hyx : y = x
    · exact hyx ▸ hx_id
    obtain ⟨β, ⟨hβ, hx_β⟩, _⟩ := exists_face_mem_torusOrbit hσ x
    obtain ⟨β', ⟨hβ', hy_β'⟩, _⟩ := exists_face_mem_torusOrbit hσ y
    have hγβ' := face_le_of_mem_torusOrbitClosure hσ hγ hβ' hy_cl hy_β'
    have hx_E : x ∈ orbitIdempotents K hcomp β :=
      (mem_orbitIdempotents_iff hcomp).mpr ⟨hx_β, (mem_rootIdempotents_iff hcomp).mp hx_id⟩
    have huniq_β : HasUniquePerpRoot hi hσ hτ e₁ e₂ β := fun r hr => by_contra fun h => by
      rw [theorem_7_1_part2 (K := K) hcomp hβ ⟨r, hr, by tauto⟩] at hx_E; exact hx_E
    have hx_ones : ∀ u ∈ dualSemigroupPerp hi σ (τ ⊔ β), x (charMonomial K u) = 1 := by
      rw [theorem_7_1_part3 hcomp hβ huniq_β] at hx_E
      exact hx_E.2
    have hsupτ : ∀ δ : PointedCone ℝ V,
        τ ⊔ (δ ⊔ hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)}) = τ ⊔ δ := fun δ =>
      le_antisymm (sup_le le_sup_left (sup_le le_sup_right ((by
        rw [hull, Submodule.span_le, Set.singleton_subset_iff]
        exact ρ.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ) :
          _ ≤ τ).trans le_sup_left)))
        (sup_le le_sup_left (le_sup_left.trans le_sup_right))
    have hy_of_face : ∀ {δ : PointedCone ℝ V}, δ.IsFaceOf σ → HasUniquePerpRoot hi hσ hτ e₁ e₂ δ →
        y ∈ torusOrbit K hi σ δ → τ ⊔ δ = τ ⊔ β → y ∈ rootIdempotents K hcomp := by
      intro δ hδ huniq_δ hy_δ hτδ
      have hy_E : y ∈ orbitIdempotents K hcomp δ := by
        rw [theorem_7_1_part3 hcomp hδ huniq_δ]
        exact ⟨hy_δ, fun u hu =>
          (demazureActPoint_charMonomial_eq_of_perp_tau_sup hσ hτ ρ he t x hu).trans
            (hx_ones u (hτδ ▸ hu))⟩
      exact (mem_rootIdempotents_iff hcomp).mpr ((mem_orbitIdempotents_iff hcomp).mp hy_E).2
    by_cases hmem_ρ : i (primitiveGenerator hi hσ ρ') ∈ β
    · obtain ⟨_, hperp_β', hβ_eq⟩ :=
        demazureActPoint_of_ray_mem hσ ρ' he hβ hβ' hmem_ρ hx_β hy_β' hyx
      have hβ_eq' : β = β' ⊔ hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)} := by
        simpa [ρ', primitiveGenerator_faceEmbedding] using hβ_eq
      refine hy_of_face hβ' (fun r hr => ?_) hy_β' (hβ_eq' ▸ (hsupτ β').symm)
      by_cases hrρ : r = ρ
      · subst hrρ; classical
        rcases huniq r hρ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(by simp [e, gammaPerpRoot, h1] : e = e₁ r) ▸ hperp_β',
            fun h => h2 (memConePerp_mono hγβ' h)⟩
        · exact Or.inr ⟨fun h => h1 (memConePerp_mono hγβ' h),
            (by simp [e, gammaPerpRoot, h1] : e = e₂ r) ▸ hperp_β'⟩
      · have hrβ : RayNotInFace hi hσ hτ β r := (rayNotInFace_iff ..).mpr fun hmem_r => by
          rcases Submodule.mem_sup.mp (hβ_eq ▸ hmem_r) with ⟨b, hb, z, hz, hbz⟩
          rcases PointedCone.mem_hull_singleton.mp hz with ⟨c, _, rfl⟩
          have h0 := congrArg (hi.realCharacter e) hbz
          rw [map_add, map_smul, smul_eq_mul, memConePerp_apply hperp_β' hb, zero_add,
            hi.realCharacter_apply, demazure_self he, hi.realCharacter_apply,
            gammaPerpRoot_eval_ray_ne hcomp huniq hrρ] at h0
          have hc0 : c = 0 := by norm_num at h0; exact h0
          subst hc0; simp only [zero_smul, add_zero] at hbz
          exact (rayNotInFace_iff ..).mp hr (hbz ▸ hb)
        have h1 := huniq_β r hrβ
        have hS : ∀ f : N →+ ℤ, f (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 0 →
            (MemConePerp hi β f ↔ MemConePerp hi β' f) := fun f hf => by
          rw [hβ_eq', show hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)} = hull ℝ
            (i '' ((fun q => primitiveGenerator hi (hσ.of_isFaceOf hτ) q) ''
              (({ρ} : Finset (ToricRay τ)) : Set (ToricRay τ)))) by simp]
          exact memConePerp_sup_hull_iff hσ hτ {ρ} f (by simpa using hf)
        rwa [hS (e₁ r) (hcomp.pairing_fst_ne r ρ (Ne.symm hrρ)),
          hS (e₂ r) (hcomp.pairing_snd_ne r ρ (Ne.symm hrρ))] at h1
    · have hperp_β : MemConePerp hi β e := by_contra fun hnp =>
        hyx (demazureActPoint_eq_self_of_not_memConePerp hσ ρ' he hβ hmem_ρ hnp hx_β t)
      obtain ⟨_, _, _, hmeet_β, _, hsub⟩ := akz2012_prop_2_1 hσ ρ' he hβ hperp_β hx_β
      rcases hsub ⟨t, rfl⟩ with hy_β | hy_sup
      · have hm : y ∈ {z | ∃ s : K, z = demazureActPoint hσ ρ' he s x} ∩ torusOrbit K hi σ β :=
          ⟨⟨t, rfl⟩, hy_β⟩
        rw [hmeet_β] at hm; rcases hm with ⟨a, ha⟩
        rw [ha, primitiveGenerator_faceEmbedding hi hσ hτ ρ]
        exact lemma_8_2_idempotents_invariant_oneParam hcomp ρ a hx_id
      · exact hy_of_face (sup_ray_isFaceOf_of_memConePerp hσ ρ' he hβ hperp_β)
          (by simpa [ρ', primitiveGenerator_faceEmbedding] using
            hasUniquePerpRoot_sup_hull hcomp huniq_β {ρ}) hy_sup
          (by simpa [ρ', primitiveGenerator_faceEmbedding] using hsupτ β)
  exact ⟨hgen, fun _ hg => unipotentSubgroupGamma_preserves hcomp huniq hgen hg⟩

/-- Lemma 8.4: over a field of characteristic zero, a point $x \in O_\beta$ is
fixed by the one-parameter subgroup $R_p$ ($p \in N$) if and only if $i(p) \in
\mathrm{span}_{\mathbb{R}}(\beta)$. -/
theorem lemma_8_4_fixed_under_oneParam_iff {K : Type*} [Field K] [CharZero K]
    (hσ : IsToricCone i σ) (hβ : β.IsFaceOf σ) (p : N) {x : ToricPoint K hi σ}
    (hx : x ∈ torusOrbit K hi σ β) :
    (∀ a : Kˣ, torusActPoint (oneParamSubgroup K p a) x = x) ↔
      i p ∈ Submodule.span ℝ (β : Set V) := by
  refine ⟨fun hfix => ?_, fun hp a => toricPoint_ext fun u => by
    rw [torusActPoint_charMonomial, oneParamSubgroup_apply]
    by_cases hu : u ∈ dualSemigroupPerp hi σ β
    · have h0 : hi.realCharacter u.1 (i p) = 0 :=
        (Submodule.span_le (p := LinearMap.ker (hi.realCharacter u.1)).mpr
          fun y hy => mem_dualSemigroupPerp_iff.mp hu y hy) hp
      rw [hi.realCharacter_apply] at h0; simp [show u.1 p = 0 by exact_mod_cast h0]
    · rw [torusOrbit_eq_zero_of_notMem hx hu, mul_zero]⟩
  have hzero : ∀ u : dualSemigroup hi σ, u ∈ dualSemigroupPerp hi σ β → u.1 p = 0 := fun u hu => by
    let a2 : Kˣ := Units.mk0 2 two_ne_zero
    have hev := congrArg (fun z : ToricPoint K hi σ => z (charMonomial K u)) (hfix a2)
    rw [torusActPoint_charMonomial, oneParamSubgroup_apply] at hev
    have ha1 : ((a2 ^ (u.1 p) : Kˣ) : K) = 1 :=
      mul_right_cancel₀ ((mem_torusOrbit_iff.mp hx u).mp hu) (by simpa using hev)
    have hpow : ∀ k : ℕ, (2 : K) ^ k = 1 → k = 0 := fun k hk => by_contra fun h => by
      have h1 : 2 ^ k = 1 := Nat.cast_injective (by simpa using hk : ((2 ^ k : ℕ) : K) = (1 : ℕ))
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.pos_of_ne_zero h); omega
    cases hn : u.1 p with
    | ofNat k =>
      rw [hn, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] at ha1
      simp [hpow k (by simpa [a2] using ha1)]
    | negSucc k =>
      rw [hn, zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_eq_one] at ha1
      exact absurd (hpow (k + 1) (by simpa [a2] using ha1)) (Nat.succ_ne_zero k)
  rw [← mem_coneSublattice]; by_contra hp_not
  have _ : Module.Finite ℤ N := hi.finite
  have _ : Module.Free ℤ (N ⧸ coneSublattice i β) := free_quotient_coneSublattice
  let b := Module.Free.chooseBasis ℤ (N ⧸ coneSublattice i β)
  obtain ⟨j, hj⟩ : ∃ j, b.repr (QuotientAddGroup.mk' (coneSublattice i β) p) j ≠ 0 :=
    by_contra fun hall => hp_not ((QuotientAddGroup.eq_zero_iff p).mp
      (b.repr.injective (by ext j; push Not at hall; exact (hall j).trans (by simp))))
  let φ : (N ⧸ coneSublattice i β) →+ ℤ :=
    ((Finsupp.lapply j).comp b.repr.toLinearMap).toAddMonoidHom
  let u : N →+ ℤ := φ.comp (QuotientAddGroup.mk' (coneSublattice i β))
  have hu_β : ∀ y ∈ β, hi.realCharacter u y = 0 := fun _ hy =>
    IsLatticeRational.realCharacter_comp_mk'_eq_zero (hσ.of_isFaceOf hβ).rational hi φ hy
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hβ
  have hm_perp : ⟨m, hm_mem⟩ ∈ dualSemigroupPerp hi σ β :=
    mem_dualSemigroupPerp_iff.mpr fun _ hy => (hm_eq ▸ hy).2
  obtain ⟨n, hn_mem⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm_mem
    (by rw [hm_eq, mem_dualSemigroup]; exact fun y hy => by rw [hu_β y hy])
  have hsum_p := hzero ⟨u + n • m, hn_mem⟩ (mem_dualSemigroupPerp_iff.mpr fun y hy => by
    simp [map_add, map_nsmul, hu_β y hy, mem_dualSemigroupPerp_iff.mp hm_perp y hy])
  simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hzero ⟨m, hm_mem⟩ hm_perp,
    smul_zero, add_zero] at hsum_p
  exact hj hsum_p

private lemma face_eq_sup_hull_rays_of_between (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    (hγ : γ.IsFaceOf σ) (hβ : β.IsFaceOf σ) (hγβ : γ ≤ β) (hβτγ : β ≤ τ ⊔ γ)
    (S : Finset (ToricRay τ))
    (hS : ∀ ρ, ρ ∈ S ↔ i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∈ β ∧
      RayNotInFace hi hσ hτ γ ρ) :
    β = γ ⊔ hull ℝ (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
      (S : Set (ToricRay τ)))) := by
  refine le_antisymm (le_trans ((hσ.of_isFaceOf hβ).hull_primitiveGenerator hi).ge ?_)
    (sup_le hγβ (by
      rw [hull, Submodule.span_le]
      rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      exact ((hS ρ).mp hρ).1))
  rw [hull, Submodule.span_le]; rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; set q' := faceEmbedding hβ q
  have hq'_eq : primitiveGenerator hi (hσ.of_isFaceOf hβ) q = primitiveGenerator hi hσ q' :=
    (primitiveGenerator_faceEmbedding ..).symm
  rw [hq'_eq]
  rcases Submodule.mem_sup.mp (hβτγ (hq'_eq ▸ q.1.2.le (primitiveGenerator_mem hi _ q))) with
    ⟨a, ha, b, hb, hab⟩
  have hsal_q' : (q'.toPointedCone : ConvexCone ℝ V).Salient :=
    fun x hx hne hneg => hσ.salient x (q'.1.2.le hx) hne (q'.1.2.le hneg)
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero] at hab
    have hq'_le_τ : q'.toPointedCone ≤ τ := by
      rw [q'.eq_hull_singleton hsal_q' (primitiveGenerator_mem hi hσ q') (fun h0 =>
        primitiveGenerator_ne_zero hi hσ q' (hi.injective (by simpa using h0))),
        hull, Submodule.span_le, Set.singleton_subset_iff]; exact hab ▸ ha
    rcases (ToricRay.range_faceEmbedding hτ ▸ hq'_le_τ : q' ∈ Set.range (faceEmbedding hτ)) with
      ⟨ρ, hρ_eq⟩
    have hpg : primitiveGenerator hi hσ q' = primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ :=
      hρ_eq ▸ (primitiveGenerator_faceEmbedding hi hσ hτ ρ)
    rw [hpg]; by_cases hρ_γ : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∈ γ
    · exact Submodule.mem_sup_left hρ_γ
    · exact Submodule.mem_sup_right (subset_hull ⟨_, ⟨ρ, (hS ρ).mpr
        ⟨hpg ▸ hq'_eq ▸ q.1.2.le (primitiveGenerator_mem hi _ q),
          (rayNotInFace_iff ..).mpr hρ_γ⟩, rfl⟩, rfl⟩)
  · exact Submodule.mem_sup_left <| (show q'.toPointedCone ≤ γ by
      rw [q'.eq_hull_singleton hsal_q' (q'.1.2.mem_of_add_mem_right (hτ.le ha) (hγ.le hb)
        (hab.symm ▸ primitiveGenerator_mem hi hσ q')) hb0, hull, Submodule.span_le,
        Set.singleton_subset_iff]; exact hb) (primitiveGenerator_mem hi hσ q')

private lemma unipotentGammaOrbit_distinguishedPoint_eq {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    let hτγ : (τ ⊔ γ).IsFaceOf σ :=
      lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ)
    unipotentGammaOrbit K hcomp huniq (distinguishedPoint K hi σ (τ ⊔ γ) hτγ.le) =
      torusOrbitClosure K hi σ γ ∩
        {x | ∀ u ∈ dualSemigroupPerp hi σ (τ ⊔ γ), x (charMonomial K u) = 1} := by
  classical
  dsimp only
  have _ : Finite (ToricRay τ) := ToricRay.finite_of_fg (hσ.of_isFaceOf hτ).fg
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
  have hτγ := lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ)
  set x₀ := distinguishedPoint K hi σ (τ ⊔ γ) hτγ.le
  set Z : Set (ToricPoint K hi σ) := torusOrbitClosure K hi σ γ ∩
    {x | ∀ u ∈ dualSemigroupPerp hi σ (τ ⊔ γ), x (charMonomial K u) = 1}
  refine Set.Subset.antisymm (fun _ ⟨g, hg, hy⟩ => hy ▸ unipotentSubgroupGamma_preserves hcomp huniq
    (P := (· ∈ Z)) (fun ρ hρ t z ⟨hz_cl, hz_ones⟩ =>
      ⟨demazureActPoint_mem_torusOrbitClosure_of_perp hσ _ _ hγ
        (gammaPerpRoot_memConePerp hcomp huniq hρ) hz_cl t, fun u hu =>
          (demazureActPoint_charMonomial_eq_of_perp_tau_sup hσ hτ ρ _ t z hu).trans (hz_ones u hu)⟩)
    hg x₀ ⟨(mem_torusOrbitClosure_iff hγ.le).mpr fun u hu =>
        distinguishedPoint_charMonomial_of_notMem hτγ.le fun h => hu
          ((IsLatticeRational.le_iff_dualSemigroupPerp_le hi hσ.rational hγ hτγ).mp le_sup_right h),
      fun u hu => distinguishedPoint_charMonomial_of_mem hτγ.le hu⟩) ?_
  suffices hmain : ∀ k : ℕ, ∀ (β : PointedCone ℝ V) (hβ : β.IsFaceOf σ),
      (Finset.univ.filter (fun ρ : ToricRay τ => RayNotInFace hi hσ hτ β ρ)).card = k →
      ∀ x ∈ Z, x ∈ torusOrbit K hi σ β → x ∈ unipotentGammaOrbit K hcomp huniq x₀ by
    intro x hx; obtain ⟨β, ⟨hβ, hx_β⟩, _⟩ := exists_face_mem_torusOrbit hσ x
    exact hmain _ β hβ rfl x hx hx_β
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hβ hcard x ⟨hx_cl, hx_ones⟩ hx_β
    have hγβ := face_le_of_mem_torusOrbitClosure hσ hγ hβ hx_cl hx_β
    have hβτγ : β ≤ τ ⊔ γ :=
      (IsLatticeRational.le_iff_dualSemigroupPerp_le hi hσ.rational hβ hτγ).mpr fun u hu =>
        (mem_torusOrbit_iff.mp hx_β u).mpr (by rw [hx_ones u hu]; exact one_ne_zero)
    by_cases hk0 : k = 0
    · subst hk0
      have hβ_eq : β = τ ⊔ γ :=
        le_antisymm hβτγ (sup_le (tau_le_of_missingRays_card_zero hcard) hγβ)
      refine ⟨1, Subgroup.one_mem _, toricPoint_ext fun u => ?_⟩; rw [Equiv.Perm.one_apply]
      by_cases hu : u ∈ dualSemigroupPerp hi σ (τ ⊔ γ)
      · rw [hx_ones u hu, distinguishedPoint_charMonomial_of_mem hτγ.le hu]
      · rw [distinguishedPoint_charMonomial_of_notMem hτγ.le hu,
          torusOrbit_eq_zero_of_notMem hx_β (hβ_eq.symm ▸ hu)]
    · rcases Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk0) with ⟨ρ, hρ_mem⟩
      have hρ_β : RayNotInFace hi hσ hτ β ρ := (Finset.mem_filter.mp hρ_mem).2
      have hρ_γ : RayNotInFace hi hσ hτ γ ρ :=
        (rayNotInFace_iff ..).mpr fun h => (rayNotInFace_iff ..).mp hρ_β (hγβ h)
      set ρ' := faceEmbedding hτ ρ; set e := gammaPerpRoot hcomp huniq ρ
      have he := gammaPerpRoot_isDemazureRoot hcomp huniq ρ
      have he_γ := gammaPerpRoot_memConePerp hcomp huniq hρ_γ
      have hperp_β : MemConePerp hi β e := by
        let Sβ : Finset (ToricRay τ) := Finset.univ.filter fun r =>
          i (primitiveGenerator hi (hσ.of_isFaceOf hτ) r) ∈ β ∧ RayNotInFace hi hσ hτ γ r
        have hSβ : ∀ r, r ∈ Sβ ↔ i (primitiveGenerator hi (hσ.of_isFaceOf hτ) r) ∈ β ∧
            RayNotInFace hi hσ hτ γ r := fun _ => by simp [Sβ]
        rw [face_eq_sup_hull_rays_of_between hσ hτ hγ hβ hγβ hβτγ Sβ hSβ,
          memConePerp_sup_hull_iff hσ hτ Sβ e fun r hr => gammaPerpRoot_eval_ray_ne hcomp huniq
            fun heq => (rayNotInFace_iff ..).mp hρ_β (heq ▸ ((hSβ r).mp hr).1)]; exact he_γ
      obtain ⟨t₀, _, hx'_orb, _, _, _⟩ := akz2012_prop_2_1 hσ ρ' he hβ hperp_β hx_β
      obtain ⟨g, hg, hxg⟩ := ih _ (hcard ▸ card_missingRays_sup_lt ρ hρ_β) _
        (sup_ray_isFaceOf_of_memConePerp hσ ρ' he hβ hperp_β) rfl _
        ⟨demazureActPoint_mem_torusOrbitClosure_of_perp hσ ρ' he hγ he_γ hx_cl t₀, fun u hu =>
          (demazureActPoint_charMonomial_eq_of_perp_tau_sup hσ hτ ρ he t₀ x hu).trans
            (hx_ones u hu)⟩ hx'_orb
      refine ⟨demazureActPerm hσ ρ' he (-t₀) * g,
        Subgroup.mul_mem _ (Subgroup.subset_closure ⟨ρ, hρ_γ, -t₀, rfl⟩) hg, ?_⟩
      change x = demazureActPoint hσ ρ' he (-t₀) (g x₀)
      rw [← hxg, ← demazureActPoint_add, add_neg_cancel, demazureActPoint_zero]

/-- Lemma 8.5: the Zariski closure of $E_\gamma$ is contained in the
$H_\gamma$-orbit of the distinguished point $x_{\mathrm{cone}(\tau,\gamma)}$. -/
theorem lemma_8_5_closure_subset_unipotentOrbit {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    let hτγ : (τ ⊔ γ).IsFaceOf σ :=
      lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ)
    zariskiClosure (orbitIdempotents K hcomp γ) ⊆
      unipotentGammaOrbit K hcomp huniq (distinguishedPoint K hi σ (τ ⊔ γ) hτγ.le) := by
  dsimp only; rw [unipotentGammaOrbit_distinguishedPoint_eq hcomp hγ huniq]
  refine zariskiClosure_minimal (fun x hx => by
    rw [theorem_7_1_part3 hcomp hγ huniq] at hx
    exact ⟨torusOrbit_subset_torusOrbitClosure hγ.le hx.1, hx.2⟩) (isZariskiClosed_iff.mpr
    ⟨Ideal.span ({f : ToricRing K hi σ | ∃ u, u ∉ dualSemigroupPerp hi σ γ ∧ f = charMonomial K u} ∪
      {f | ∃ u ∈ dualSemigroupPerp hi σ (τ ⊔ γ), f = charMonomial K u - 1}), Set.ext fun x => by
    simp only [Set.mem_inter_iff, mem_torusOrbitClosure_iff hγ.le, Set.mem_ofPred_eq,
      mem_zariskiZeroLocus_iff]
    exact ⟨fun ⟨h1, h2⟩ f hf => Submodule.span_induction
        (fun _ h => by
          rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          exacts [h1 u hu, by simp [h2 u hu]])
        (map_zero x) (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ _ ha => by simp [ha]) hf,
      fun hx => ⟨fun u hu => hx _ (Ideal.subset_span (Or.inl ⟨u, hu, rfl⟩)), fun u hu => by
        simpa [map_sub, map_one, sub_eq_zero] using
          hx _ (Ideal.subset_span (Or.inr ⟨u, hu, rfl⟩))⟩⟩⟩)

/-- Lemma 8.6: the $H_\gamma$-orbit of $x_{\mathrm{cone}(\tau,\gamma)}$ (and
hence $\overline{E_\gamma}$) is contained in the union of $E_{\mathrm{cone}(\gamma, S)}$ over
all subsets $S \subseteq \{ \rho \in \mathrm{Ray}(\tau) \mid p_\rho \notin \gamma \}$. -/
theorem lemma_8_6_unipotentOrbit_subset_union {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    let hτγ : (τ ⊔ γ).IsFaceOf σ :=
      lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ)
    (unipotentGammaOrbit K hcomp huniq (distinguishedPoint K hi σ (τ ⊔ γ) hτγ.le) ⊆
      ⋃ (S : Finset (ToricRay τ)) (_ : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ),
        orbitIdempotents K hcomp (γ ⊔ hull ℝ
          (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
            (S : Set (ToricRay τ)))))) ∧
    (zariskiClosure (orbitIdempotents K hcomp γ) ⊆
      ⋃ (S : Finset (ToricRay τ)) (_ : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ),
        orbitIdempotents K hcomp (γ ⊔ hull ℝ
          (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
            (S : Set (ToricRay τ)))))) := by
  classical
  dsimp only
  have hτγ := lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ)
  have horb : unipotentGammaOrbit K hcomp huniq (distinguishedPoint K hi σ (τ ⊔ γ) hτγ.le) ⊆
      ⋃ (S : Finset (ToricRay τ)) (_ : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ),
        orbitIdempotents K hcomp (γ ⊔ hull ℝ
          (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
            (S : Set (ToricRay τ))))) := by
    rw [unipotentGammaOrbit_distinguishedPoint_eq hcomp hγ huniq]
    intro x ⟨hx_cl, hx_ones⟩; obtain ⟨β, ⟨hβ, hx_β⟩, _⟩ := exists_face_mem_torusOrbit hσ x
    have hγβ := face_le_of_mem_torusOrbitClosure hσ hγ hβ hx_cl hx_β
    have hβτγ : β ≤ τ ⊔ γ :=
      (IsLatticeRational.le_iff_dualSemigroupPerp_le hi hσ.rational hβ hτγ).mpr fun u hu =>
        (mem_torusOrbit_iff.mp hx_β u).mpr (by rw [hx_ones u hu]; exact one_ne_zero)
    let S : Finset (ToricRay τ) := Finset.univ.filter fun ρ =>
      i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∈ β ∧ RayNotInFace hi hσ hτ γ ρ
    have hS_iff : ∀ ρ, ρ ∈ S ↔ i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∈ β ∧
        RayNotInFace hi hσ hτ γ ρ := fun _ => by simp [S]
    have hβ_eq := face_eq_sup_hull_rays_of_between hσ hτ hγ hβ hγβ hβτγ S hS_iff
    refine Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨fun ρ hρ => ((hS_iff ρ).mp hρ).2, ?_⟩⟩
    rw [← hβ_eq, theorem_7_1_part3 hcomp hβ (hβ_eq ▸ hasUniquePerpRoot_sup_hull hcomp huniq S)]
    exact ⟨hx_β, fun u hu => hx_ones u
      ((le_antisymm (sup_le le_sup_left hβτγ)
        (sup_le le_sup_left (hγβ.trans le_sup_right))) ▸ hu)⟩
  exact ⟨horb, (lemma_8_5_closure_subset_unipotentOrbit hcomp hγ huniq).trans horb⟩

/-- Lemma 8.7: whenever $E_\gamma \ne \emptyset$, the set $E_\gamma$ forms a
single $R_\tau$-orbit $R_\tau \cdot x_\gamma$ (proved by induction on the number of rays of $\tau$
outside $\gamma$ via the conjugation diagram of Section 8.2). -/
theorem lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    orbitIdempotents K hcomp γ =
      {y | ∃ t ∈ faceSubtorus K hi hσ hτ,
        y = torusActPoint t (distinguishedPoint K hi σ γ hγ.le)} := by
  classical
  have hxγ_mem := distinguishedPoint_mem_orbitIdempotents (K := K) hcomp hγ huniq
  have htrans : ∀ k : ℕ, ∀ (β : PointedCone ℝ V) (hβ : β.IsFaceOf σ)
      (_ : HasUniquePerpRoot hi hσ hτ e₁ e₂ β),
      (Finset.univ.filter (fun ρ : ToricRay τ => RayNotInFace hi hσ hτ β ρ)).card = k →
      ∀ x ∈ orbitIdempotents K hcomp β, ∀ y ∈ orbitIdempotents K hcomp β,
        ∃ t ∈ faceSubtorus K hi hσ hτ, y = torusActPoint t x := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro β hβ huniq_β hcard x hx y hy
      by_cases hk0 : k = 0
      · subst hk0; rw [theorem_7_1_part1 hcomp hβ (tau_le_of_missingRays_card_zero hcard)] at hx hy
        exact ⟨1, Subgroup.one_mem _, by rw [hx, hy, torusActPoint_one]⟩
      · rcases Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk0) with ⟨ρ, hρ_mem⟩
        have hρ : RayNotInFace hi hσ hτ β ρ := (Finset.mem_filter.mp hρ_mem).2
        set ρ' := faceEmbedding hτ ρ; set e := gammaPerpRoot hcomp huniq_β ρ
        have he := gammaPerpRoot_isDemazureRoot hcomp huniq_β ρ
        have hperp := gammaPerpRoot_memConePerp hcomp huniq_β hρ
        obtain ⟨t_x, _, hx'_orb, hmeet_x, _, _⟩ :=
          akz2012_prop_2_1 hσ ρ' he hβ hperp ((mem_orbitIdempotents_iff hcomp).mp hx).1
        obtain ⟨t_y, _, hy'_orb, _, _, _⟩ :=
          akz2012_prop_2_1 hσ ρ' he hβ hperp ((mem_orbitIdempotents_iff hcomp).mp hy).1
        set β₁ := β ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ')}
        have hE : ∀ {z : ToricPoint K hi σ} {s : K}, z ∈ orbitIdempotents K hcomp β →
            demazureActPoint hσ ρ' he s z ∈ torusOrbit K hi σ β₁ →
            demazureActPoint hσ ρ' he s z ∈ orbitIdempotents K hcomp β₁ := fun hz hzo =>
          (mem_orbitIdempotents_iff hcomp).mpr ⟨hzo, (mem_rootIdempotents_iff hcomp).mp
            (((lemma_8_3_idempotents_inter_orbitClosure_invariant (K := K) hcomp hβ huniq_β).1
              ρ hρ _ _ ⟨(mem_rootIdempotents_iff hcomp).mpr ((mem_orbitIdempotents_iff hcomp).mp
                hz).2, torusOrbit_subset_torusOrbitClosure hβ.le
                  ((mem_orbitIdempotents_iff hcomp).mp hz).1⟩).1)⟩
        obtain ⟨t, ht, hty'⟩ := ih _ (hcard ▸ card_missingRays_sup_lt ρ hρ) β₁
          (sup_ray_isFaceOf_of_memConePerp hσ ρ' he hβ hperp)
          (by simpa [β₁, ρ', primitiveGenerator_faceEmbedding] using
            hasUniquePerpRoot_sup_hull hcomp huniq_β {ρ}) rfl _ (hE hx hx'_orb) _ (hE hy hy'_orb)
        have hconj : torusActPoint t⁻¹ y = demazureActPoint hσ ρ' he
            (t_x + ((t⁻¹ (Multiplicative.ofAdd e))⁻¹ : Kˣ) * (-t_y)) x := by
          rw [show y = demazureActPoint hσ ρ' he (-t_y)
              (torusActPoint t (demazureActPoint hσ ρ' he t_x x)) by
            rw [← hty', ← demazureActPoint_add, add_neg_cancel, demazureActPoint_zero],
            torusActPoint_demazureActPoint, ← torusActPoint_mul, show t⁻¹ * t = 1 by ext u; simp,
            torusActPoint_one, ← demazureActPoint_add]
        have hm : torusActPoint t⁻¹ y ∈ {z | ∃ s : K, z = demazureActPoint hσ ρ' he s x} ∩
            torusOrbit K hi σ β :=
          ⟨⟨_, hconj⟩, (torusActPoint_mem_torusOrbit_iff t⁻¹).mpr
            ((mem_orbitIdempotents_iff hcomp).mp hy).1⟩
        rw [hmeet_x] at hm; rcases hm with ⟨a, ha⟩
        refine ⟨t * oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a,
          Subgroup.mul_mem _ ht (by
            rw [faceSubtorus_def]; exact Subgroup.subset_closure ⟨ρ, a, rfl⟩),
          by rw [torusActPoint_mul, ← primitiveGenerator_faceEmbedding hi hσ hτ ρ, ← ha,
            ← torusActPoint_mul, show t * t⁻¹ = 1 by ext u; simp, torusActPoint_one]⟩
  exact Set.Subset.antisymm (fun y hy => htrans _ γ hγ huniq rfl _ hxγ_mem y hy)
    fun _ ⟨_, ht, hy⟩ => hy ▸ (lemma_8_2_idempotents_invariant_faceSubtorus hcomp ht).2 γ _ hxγ_mem

private lemma torusActPoint_mem_zariskiClosure {K : Type*} [CommRing K]
    {A : Set (ToricPoint K hi σ)} (t : LatticeTorus K N) (hinv : ∀ z ∈ A, torusActPoint t z ∈ A)
    {x : ToricPoint K hi σ} (hx : x ∈ zariskiClosure A) :
    torusActPoint t x ∈ zariskiClosure A := by
  let φ : ToricRing K hi σ →ₐ[K] ToricRing K hi σ :=
    AddMonoidAlgebra.lift K (ToricRing K hi σ) (dualSemigroup hi σ)
      { toFun := fun u => ((t (Multiplicative.ofAdd (Multiplicative.toAdd u).1) : Kˣ) : K) •
          charMonomial K (Multiplicative.toAdd u)
        map_one' := by simp [charMonomial_zero]
        map_mul' := fun _ _ => by
          rw [smul_mul_smul_comm, ← charMonomial_add]; congr 1
          rw [← Units.val_mul, ← map_mul]; rfl }
  have heq : ∀ z : ToricPoint K hi σ, torusActPoint t z = z.comp φ := fun z =>
    toricPoint_ext fun u => by
      rw [torusActPoint_charMonomial]; change _ = z (φ (charMonomial K u))
      rw [show φ (charMonomial K u) = ((t (Multiplicative.ofAdd u.1) : Kˣ) : K) • charMonomial K u
        by simp [φ, charMonomial_def], map_smul, smul_eq_mul]
  refine (mem_zariskiClosure_iff ..).mpr fun f hf => ?_
  rw [heq x]
  exact (mem_zariskiClosure_iff ..).mp hx (φ f) fun z hz => by
    change (z.comp φ) f = 0
    rw [← heq z]
    exact hf _ (hinv z hz)

/-- Lemma 8.8: over a field of characteristic zero, for every subset
$S \subseteq \{ \rho \in \mathrm{Ray}(\tau) \mid p_\rho \notin \gamma \}$, the orbit idempotents
$E_{\mathrm{cone}(\gamma, S)}$ are contained in the Zariski closure $\overline{E_\gamma}$. -/
theorem lemma_8_8_face_orbitIdempotents_subset_closure {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) (S : Finset (ToricRay τ))
    (hS : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ) :
    orbitIdempotents K hcomp (γ ⊔ hull ℝ
        (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
          (S : Set (ToricRay τ))))) ⊆
      zariskiClosure (orbitIdempotents K hcomp γ) := by
  classical
  have hstep : ∀ (β : PointedCone ℝ V) (hβ : β.IsFaceOf σ)
      (_ : HasUniquePerpRoot hi hσ hτ e₁ e₂ β) (ρ : ToricRay τ)
      (_ : RayNotInFace hi hσ hτ β ρ),
      orbitIdempotents K hcomp (β ⊔ hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)}) ⊆
        zariskiClosure (orbitIdempotents K hcomp β) := by
    intro β hβ huniq_β ρ hρ; set ρ' := faceEmbedding hτ ρ
    have he := gammaPerpRoot_isDemazureRoot hcomp huniq_β ρ
    have hperp := gammaPerpRoot_memConePerp hcomp huniq_β hρ
    set β₁ := β ⊔ hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)}
    have hβ₁_eq : β₁ = β ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ')} := by
      simp [β₁, ρ', primitiveGenerator_faceEmbedding]
    have hβ₁ : β₁.IsFaceOf σ := hβ₁_eq ▸ sup_ray_isFaceOf_of_memConePerp hσ ρ' he hβ hperp
    have huniq_β₁ : HasUniquePerpRoot hi hσ hτ e₁ e₂ β₁ := by
      simpa [β₁] using hasUniquePerpRoot_sup_hull hcomp huniq_β {ρ}
    set x := distinguishedPoint K hi σ β hβ.le
    have hx_orb := distinguishedPoint_mem_torusOrbit (K := K) (hi := hi) hβ.le
    have hx_E := distinguishedPoint_mem_orbitIdempotents (K := K) hcomp hβ huniq_β
    obtain ⟨t₀, _, hx'_orb, _, _, _⟩ := akz2012_prop_2_1 hσ ρ' he hβ hperp hx_orb
    set x' := demazureActPoint hσ ρ' he t₀ x
    have hx'_E : x' ∈ orbitIdempotents K hcomp β₁ := hβ₁_eq.symm ▸
      (mem_orbitIdempotents_iff hcomp).mpr ⟨hx'_orb, (mem_rootIdempotents_iff hcomp).mp
        ((lemma_8_3_idempotents_inter_orbitClosure_invariant hcomp hβ huniq_β).1 ρ hρ t₀ x
          ⟨(mem_rootIdempotents_iff hcomp).mpr ((mem_orbitIdempotents_iff hcomp).mp hx_E).2,
            torusOrbit_subset_torusOrbitClosure hβ.le hx_orb⟩).1⟩
    have hx'_cl : x' ∈ zariskiClosure (orbitIdempotents K hcomp β) := by
      have hx'_mem : x' ∈ zariskiClosure {y | ∃ a : Kˣ,
          y = torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ') a) x} := by
        rw [zariskiClosure_oneParamOrbit_eq_demazureOrbit hσ ρ' he hβ hperp hx_orb]
        exact ⟨t₀, rfl⟩
      refine zariskiClosure_minimal (fun _ hz => ?_) (isZariskiClosed_zariskiClosure _) hx'_mem
      rcases hz with ⟨a, rfl⟩; exact subset_zariskiClosure _ <|
        (lemma_8_2_idempotents_invariant_faceSubtorus hcomp (by
          rw [faceSubtorus_def, primitiveGenerator_faceEmbedding hi hσ hτ ρ]
          exact Subgroup.subset_closure ⟨ρ, a, rfl⟩)).2 β x hx_E
    intro y hy
    rw [lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit hcomp hβ₁ huniq_β₁] at hy hx'_E
    rcases hy with ⟨t₁, ht₁, rfl⟩; rcases hx'_E with ⟨t₂, ht₂, hx'_eq⟩
    rw [show torusActPoint t₁ (distinguishedPoint K hi σ β₁ hβ₁.le) = torusActPoint (t₁ * t₂⁻¹) x'
      by rw [hx'_eq, ← torusActPoint_mul, show t₁ * t₂⁻¹ * t₂ = t₁ by ext u; simp]]
    exact torusActPoint_mem_zariskiClosure (t₁ * t₂⁻¹)
      (fun z hz => (lemma_8_2_idempotents_invariant_faceSubtorus hcomp
        (Subgroup.mul_mem _ ht₁ (Subgroup.inv_mem _ ht₂))).2 β z hz) hx'_cl
  induction S using Finset.induction_on with
  | empty => simpa using subset_zariskiClosure (orbitIdempotents K hcomp γ)
  | @insert ρ S hρ_notS ih =>
    have hS' : ∀ r ∈ S, RayNotInFace hi hσ hτ γ r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    set β := γ ⊔ hull ℝ (i '' ((fun q => primitiveGenerator hi (hσ.of_isFaceOf hτ) q) ''
      (S : Set (ToricRay τ))))
    have hβ_ins : γ ⊔ hull ℝ (i '' ((fun q => primitiveGenerator hi (hσ.of_isFaceOf hτ) q) ''
        ((insert ρ S : Finset (ToricRay τ)) : Set (ToricRay τ)))) =
        β ⊔ hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)} := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq, ← Set.singleton_union, hull,
        Submodule.span_union, sup_comm (Submodule.span _ {i (primitiveGenerator hi _ ρ)}),
        ← sup_assoc]
    have hρ_β : RayNotInFace hi hσ hτ β ρ := (rayNotInFace_iff ..).mpr fun hmem => by
      have h0 := memConePerp_apply ((memConePerp_sup_hull_iff hσ hτ S _ fun q hq =>
        gammaPerpRoot_eval_ray_ne hcomp huniq fun heq => by subst heq; exact hρ_notS hq).mpr
          (gammaPerpRoot_memConePerp hcomp huniq (hS ρ (Finset.mem_insert_self ρ S)))) hmem
      rw [hi.realCharacter_apply, ← primitiveGenerator_faceEmbedding hi hσ hτ ρ,
        demazure_self (gammaPerpRoot_isDemazureRoot hcomp huniq ρ)] at h0; norm_num at h0
    rw [hβ_ins]
    exact (hstep β (lemma_7_2_sup_isFaceOf hcomp hγ (fun r hr => huniq.mem_or r hr) S hS')
      (hasUniquePerpRoot_sup_hull hcomp huniq S) ρ hρ_β).trans
      (zariskiClosure_minimal (ih hS') (isZariskiClosed_zariskiClosure _))

/-- Theorem 8.1 (`\label{idem_thm_2}`, all three parts with sharp repairs): over a field of
characteristic zero, for any face $\gamma \preceq \sigma$ satisfying `HasUniquePerpRoot`:
1. $\overline{E_\gamma} = \bigcup_{S} E_{\mathrm{cone}(\gamma, S)}$ over subsets
   $S \subseteq \{\rho \in \mathrm{Ray}(\tau) \mid p_\rho \notin \gamma\}$.
2. $E_\gamma = R_\tau \cdot x_\gamma$ is a single orbit of the face subtorus $R_\tau$.
3. $\overline{E_\gamma} = H_\gamma \cdot x_{\mathrm{cone}(\tau,\gamma)}$ is a single orbit of the
   repaired unipotent subgroup $H_\gamma$ (generated by the roots in $\gamma^\perp$). -/
theorem theorem_8_1_idempotent_closure {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    let hτγ : (τ ⊔ γ).IsFaceOf σ :=
      lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ (fun ρ hρ => huniq.mem_or ρ hρ)
    (zariskiClosure (orbitIdempotents K hcomp γ) =
      ⋃ (S : Finset (ToricRay τ)) (_ : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ),
        orbitIdempotents K hcomp (γ ⊔ hull ℝ
          (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
            (S : Set (ToricRay τ)))))) ∧
    (orbitIdempotents K hcomp γ =
      {y | ∃ t ∈ faceSubtorus K hi hσ hτ,
        y = torusActPoint t (distinguishedPoint K hi σ γ hγ.le)}) ∧
    (zariskiClosure (orbitIdempotents K hcomp γ) =
      unipotentGammaOrbit K hcomp huniq (distinguishedPoint K hi σ (τ ⊔ γ) hτγ.le)) := by
  dsimp only
  have h5 := lemma_8_5_closure_subset_unipotentOrbit (K := K) hcomp hγ huniq
  have h6 := lemma_8_6_unipotentOrbit_subset_union (K := K) hcomp hγ huniq
  have h8 := Set.iUnion₂_subset fun S hS =>
    lemma_8_8_face_orbitIdempotents_subset_closure (K := K) hcomp hγ huniq S hS
  exact ⟨Set.Subset.antisymm h6.2 h8,
    lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit hcomp hγ huniq,
    Set.Subset.antisymm h5 (h6.1.trans h8)⟩

private lemma baer_additive_units (K : Type*) [Field K] [IsAlgClosed K] :
    Module.Baer ℤ (Additive Kˣ) := fun I g => by
  let a : ℤ := Submodule.IsPrincipal.generator I
  have hspan : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  by_cases ha0 : a = 0
  · refine ⟨0, fun k hk => ?_⟩
    have hk0 : k = 0 := by rw [hspan, ha0, Ideal.span_singleton_zero] at hk; exact hk
    subst hk0; simp [show (⟨0, hk⟩ : I) = 0 from rfl]
  · have hm_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
    have hm_mem : (a.natAbs : ℤ) ∈ I :=
      hspan ▸ Ideal.mem_span_singleton.mpr (Int.dvd_natAbs.mpr dvd_rfl)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (Additive.toMul (g ⟨(a.natAbs : ℤ), hm_mem⟩) : Kˣ).1 hm_pos
    let d : Additive Kˣ := Additive.ofMul (Units.mk0 r fun h0 => Units.ne_zero _
      (by rw [h0, zero_pow (Nat.ne_of_gt hm_pos)] at hr; exact hr.symm))
    have hd : (a.natAbs : ℤ) • d = g ⟨(a.natAbs : ℤ), hm_mem⟩ := by
      rw [natCast_zsmul]; exact Additive.toMul.injective (Units.ext (by simp [d, hr]))
    refine ⟨LinearMap.toSpanSingleton ℤ (Additive Kˣ) d, fun k hk => ?_⟩
    rcases Int.natAbs_dvd.mpr (Ideal.mem_span_singleton.mp (hspan ▸ hk)) with ⟨q, rfl⟩
    have hk_eq : (⟨(a.natAbs : ℤ) * q, hk⟩ : I) = q • ⟨(a.natAbs : ℤ), hm_mem⟩ := by
      ext; simp [mul_comm]
    conv_lhs => rw [LinearMap.toSpanSingleton_apply, mul_comm, mul_zsmul, hd]
    rw [← map_zsmul, ← hk_eq]

/-- Theorem 8.1(2) in the active case: when $K$ is algebraically closed and the character
differences $\{e_2^{(\rho)} - e_1^{(\rho)}\}_{\rho \in \mathrm{Ray}(\tau)}$ are
$\mathbb{Z}$-linearly independent (active unit group $G$), the conjugation subtorus equals $R_\tau$,
so $E_\gamma = T_{\mathrm{conj}} \cdot x_\gamma$. -/
theorem theorem_8_1_part2_active_conj_orbit {K : Type*} [Field K] [IsAlgClosed K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (hlin : LinearIndependent ℤ (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ))
    (hγ : γ.IsFaceOf σ) (huniq : HasUniquePerpRoot hi hσ hτ e₁ e₂ γ) :
    conjSubtorus K hcomp = faceSubtorus K hi hσ hτ ∧
      orbitIdempotents K hcomp γ =
        {y | ∃ t ∈ conjSubtorus K hcomp,
          y = torusActPoint t (distinguishedPoint K hi σ γ hγ.le)} := by
  classical
  have hconj_eq : conjSubtorus K hcomp = faceSubtorus K hi hσ hτ := by
    refine le_antisymm (fun _ ⟨_, hg⟩ => by
      rw [← hg, faceSubtorus_def]
      exact Subgroup.prod_mem _ fun ρ _ => Subgroup.subset_closure ⟨ρ, _, rfl⟩) ?_
    rw [faceSubtorus_def, Subgroup.closure_le]; rintro _ ⟨ρ₀, c, rfl⟩
    let eP := (quotientConeSublatticeCharEquiv hi (hσ.of_isFaceOf hτ).rational).symm
    let f : (ToricRay τ → ℤ) →+ ((N ⧸ coneSublattice i τ) →+ ℤ) :=
      { toFun := fun g => ∑ ρ : ToricRay τ, g ρ • eP (rootCharDiff hcomp ρ), map_zero' := by simp
        map_add' := fun _ _ => by simp [add_zsmul, Finset.sum_add_distrib] }
    have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun g hg =>
      funext <| Fintype.linearIndependent_iff.mp hlin g <| AddMonoidHom.ext fun n => by
        have h0 : AddMonoidHom.eval (QuotientAddGroup.mk n)
            (∑ ρ : ToricRay τ, g ρ • eP (rootCharDiff hcomp ρ)) = 0 := by
          change AddMonoidHom.eval _ (f g) = _; rw [hg]; rfl
        have hv : ∀ ρ : ToricRay τ, eP (rootCharDiff hcomp ρ) (QuotientAddGroup.mk n) =
            (e₂ ρ - e₁ ρ) n := fun ρ => by
          simp [eP, rootCharDiff_coe]
        rw [map_sum] at h0
        change AddMonoidHom.eval n (∑ ρ : ToricRay τ, g ρ • (e₂ ρ - e₁ ρ)) = 0
        rw [map_sum]; simpa [AddMonoidHom.zsmul_apply, hv] using h0
    let eval₀ : (ToricRay τ → ℤ) →+ Additive Kˣ :=
      ⟨⟨fun g => g ρ₀ • Additive.ofMul c, by simp⟩, fun _ _ => by simp [add_zsmul]⟩
    obtain ⟨ψ, hψ⟩ :=
      Module.Baer.extension_property_addMonoidHom (baer_additive_units K) f hf_inj eval₀
    let t : Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ :=
      AddMonoidHom.toMultiplicative (ψ.comp eP.toAddMonoidHom)
    refine ⟨t, ?_⟩
    change ∏ ρ : ToricRay τ, oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)
      (t (Multiplicative.ofAdd (rootCharDiff hcomp ρ))) = _
    have ht_val : ∀ ρ : ToricRay τ,
        t (Multiplicative.ofAdd (rootCharDiff hcomp ρ)) = if ρ = ρ₀ then c else 1 := fun ρ => by
      have h1 := congrArg (fun φ => Additive.toMul (φ (Pi.single ρ 1))) hψ
      simp only [AddMonoidHom.comp_apply, show f (Pi.single ρ 1) = eP (rootCharDiff hcomp ρ) by
        simp [f], eval₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
      change Additive.toMul (ψ (eP (rootCharDiff hcomp ρ))) = _
      rw [h1]; split_ifs with h
      · subst h; simp
      · simp [Pi.single_eq_of_ne (Ne.symm h)]
    simp_rw [ht_val]
    rw [Finset.prod_eq_single ρ₀ (fun _ _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ ρ₀) h)]; simp
  exact ⟨hconj_eq, hconj_eq.symm ▸
    lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit hcomp hγ huniq⟩
end Section82Lemmas

section Section8Counterexamples

private abbrev i2 : (Fin 2 → ℤ) →+ (Fin 2 → ℝ) := (Int.castAddHom ℝ).compLeft (Fin 2)
private lemma hi2 : IsIntegralLattice i2 := isIntegralLattice_intCast 2
private noncomputable abbrev qC2 := quadrantCone2
private noncomputable abbrev qFst := quadrantRay2Fst
private noncomputable abbrev qSnd := quadrantRay2Snd
private lemma hC2 : IsToricCone i2 qC2 := isToricCone_quadrantCone2
private lemma hFst : qFst.IsFaceOf qC2 := quadrantRay2Fst_isFaceOf_quadrantCone2
private lemma hSnd : qSnd.IsFaceOf qC2 := quadrantRay2Snd_isFaceOf_quadrantCone2
private lemma hBot2 : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf qC2 := bot_isFaceOf_quadrantCone2
private def vec2 (a b : ℤ) : (Fin 2 → ℤ) →+ ℤ :=
  ⟨⟨fun v => a * v 0 + b * v 1, by simp⟩, fun _ _ => by simp; ring⟩
private lemma realChar_vec2 (a b : ℤ) (x : Fin 2 → ℝ) :
    hi2.realCharacter (vec2 a b) x = (a : ℝ) * x 0 + (b : ℝ) * x 1 := by
  conv_lhs => rw [show x = x 0 • i2 (Pi.single 0 1) + x 1 • i2 (Pi.single 1 1) by
    ext j; fin_cases j <;> simp [i2]]
  simp [map_add, map_smul, hi2.realCharacter_apply, vec2, mul_comm]
private lemma finrank_span_ray2 {C : PointedCone ℝ (Fin 2 → ℝ)} {k : Fin 2}
    (hs : ∀ x ∈ C, ∃ c : ℝ, c • (Pi.single k (1 : ℝ) : Fin 2 → ℝ) = x)
    (hm : (Pi.single k (1 : ℝ) : Fin 2 → ℝ) ∈ C) :
    Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin 2 → ℝ))) = 1 := by
  rw [show Submodule.span ℝ (C : Set (Fin 2 → ℝ)) = Submodule.span ℝ {(Pi.single k (1 : ℝ))} from
    le_antisymm (Submodule.span_le.mpr fun x hx => Submodule.mem_span_singleton.mpr (hs x hx))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hm))),
    finrank_span_singleton (by simp)]
private noncomputable def ray2FstSelf : ToricRay qFst :=
  ⟨⟨qFst, .refl _⟩, finrank_span_ray2 (k := 0)
    (fun x hx => ⟨x 0, by ext j; fin_cases j <;> simp [(mem_quadrantRay2Fst_iff.mp hx).2]⟩)
    (mem_quadrantRay2Fst_iff.mpr (by simp))⟩
private noncomputable def ray2Fst : ToricRay qC2 := faceEmbedding hFst ray2FstSelf
private noncomputable def ray2Snd : ToricRay qC2 :=
  faceEmbedding hSnd ⟨⟨qSnd, .refl _⟩, finrank_span_ray2 (k := 1)
    (fun x hx => ⟨x 1, by ext j; fin_cases j <;> simp [(mem_quadrantRay2Snd_iff.mp hx).1]⟩)
    (mem_quadrantRay2Snd_iff.mpr (by simp))⟩
private lemma finrank_span_bot_ne_one :
    Module.finrank ℝ
      (Submodule.span ℝ ((⊥ : PointedCone ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))) ≠ 1 := by
  rw [show Submodule.span ℝ ((⊥ : PointedCone ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = ⊥ from
    eq_bot_iff.mpr (Submodule.span_le.mpr fun _ hx => by simpa using hx), finrank_bot]; decide
private lemma ray2_eq_or (ρ : ToricRay qC2) : ρ = ray2Fst ∨ ρ = ray2Snd := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ (ρ.1.toSubmodule : Set (Fin 2 → ℝ))) = 1 := ρ.2
  rcases isFaceOf_quadrantCone2_iff.mp ρ.1.isFaceOf with h0 | h1 | h2 | h3
  · exact absurd (h0 ▸ hfin) finrank_span_bot_ne_one
  · exact Or.inl (ToricRay.toPointedCone_injective
      (h1.trans (by rw [ray2Fst, ToricRay.toPointedCone_faceEmbedding]; rfl)))
  · exact Or.inr (ToricRay.toPointedCone_injective
      (h2.trans (by rw [ray2Snd, ToricRay.toPointedCone_faceEmbedding])))
  · exfalso
    have htop : Submodule.span ℝ (qC2 : Set (Fin 2 → ℝ)) = ⊤ := eq_top_iff.mpr fun x _ => by
      rw [show x = x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) by
        ext j; fin_cases j <;> simp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
          (mem_quadrantCone2_iff.mpr (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_quadrantCone2_iff.mpr (by simp))))
    rw [h3, htop, finrank_top, Module.finrank_fin_fun] at hfin; omega
private lemma ray2FstSelf_unique (ρ : ToricRay qFst) : ρ = ray2FstSelf := by
  apply (faceEmbedding hFst).injective
  rcases ray2_eq_or (faceEmbedding hFst ρ) with h | h
  · exact h
  · have h1 : ρ.toPointedCone = qSnd := by
      simpa [ray2Snd, ToricRay.toPointedCone_faceEmbedding] using congrArg ToricRay.toPointedCone h
    have hm : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ qFst :=
      ρ.1.isFaceOf.le (show (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ ρ.toPointedCone by
        rw [h1]; exact mem_quadrantRay2Snd_iff.mpr (by simp))
    rw [mem_quadrantRay2Fst_iff] at hm; simp at hm
private lemma isPrim_ray2Fst : IsPrimitiveGenerator i2 ray2Fst (Pi.single 0 1) :=
  (isPrimitiveGenerator_iff ..).mpr ⟨by
    change i2 (Pi.single 0 1) ∈ ray2Fst.toPointedCone
    rw [ray2Fst, ToricRay.toPointedCone_faceEmbedding]
    exact mem_quadrantRay2Fst_iff.mpr (by simp [i2]),
    by simpa using (Pi.basisFun ℤ (Fin 2)).isPrimitive 0⟩
private lemma isPrim_ray2Snd : IsPrimitiveGenerator i2 ray2Snd (Pi.single 1 1) :=
  (isPrimitiveGenerator_iff ..).mpr ⟨by
    change i2 (Pi.single 1 1) ∈ ray2Snd.toPointedCone
    rw [ray2Snd, ToricRay.toPointedCone_faceEmbedding]
    exact mem_quadrantRay2Snd_iff.mpr (by simp [i2]),
    by simpa using (Pi.basisFun ℤ (Fin 2)).isPrimitive 1⟩
private lemma pg_ray2Fst : primitiveGenerator hi2 hC2 ray2Fst = Pi.single 0 1 :=
  (isPrim_ray2Fst.eq_primitiveGenerator hi2 hC2).symm
private lemma pg_ray2Snd : primitiveGenerator hi2 hC2 ray2Snd = Pi.single 1 1 :=
  (isPrim_ray2Snd.eq_primitiveGenerator hi2 hC2).symm
private lemma hcomp2 :
    IsCompatibleRootFamily hi2 hC2 hFst (fun _ => vec2 (-1) 0) (fun _ => vec2 (-1) 1) := by
  refine ⟨fun ρ => ?_, fun ρ => ?_,
    fun ρ ρ' h => absurd ((ray2FstSelf_unique ρ').trans (ray2FstSelf_unique ρ).symm) h,
    fun ρ ρ' h => absurd ((ray2FstSelf_unique ρ').trans (ray2FstSelf_unique ρ).symm) h⟩ <;>
  · rw [show faceEmbedding hFst ρ = ray2Fst by rw [ray2FstSelf_unique ρ]; rfl, isDemazureRoot_iff]
    refine ⟨by simp [pg_ray2Fst, vec2], fun ρ' hne => ?_⟩
    rcases ray2_eq_or ρ' with rfl | rfl; exacts [absurd rfl hne, by simp [pg_ray2Snd, vec2]]
private lemma qFst_sup_qSnd : qFst ⊔ qSnd = qC2 :=
  le_antisymm (sup_le hFst.le hSnd.le) fun x hx => by
    rw [mem_quadrantCone2_iff] at hx
    rw [show x = Pi.single 0 (x 0) + Pi.single 1 (x 1) by ext j; fin_cases j <;> simp]
    exact Submodule.add_mem_sup (mem_quadrantRay2Fst_iff.mpr (by simp [hx.1]))
      (mem_quadrantRay2Snd_iff.mpr (by simp [hx.2]))
private lemma huniq2 :
    HasUniquePerpRoot hi2 hC2 hFst (fun _ => vec2 (-1) 0) (fun _ => vec2 (-1) 1) qSnd :=
  fun _ _ => Or.inl ⟨(memConePerp_iff ..).mpr fun _ hy => by
      simp [realChar_vec2, (mem_quadrantRay2Snd_iff.mp hy).1], fun h => by
      have h0 := (memConePerp_iff hi2 qSnd (vec2 (-1) 1)).mp h (Pi.single 1 1)
        (mem_quadrantRay2Snd_iff.mpr (by simp)); simp [realChar_vec2] at h0⟩

/-- Counterexample witnessing that Section 8 must pick the Demazure root $e_\rho \in \gamma^\perp$
rather than the root not lying in $\gamma^\perp$: on $\mathbb{A}^2$ with
$\tau = \mathrm{cone}(p_1)$, $\gamma = \mathrm{cone}(p_2)$, $e_1 = (-1, 0) \in \gamma^\perp$,
and $e_2 = (-1, 1) \notin \gamma^\perp$, the one-parameter subgroup $H_{e_2}$ fixes
$x_{\tau \vee \gamma} = x_\sigma$, whereas $x_\gamma \in \overline{E_\gamma} \setminus
\{x_\sigma\}$. -/
theorem section_8_not_perp_root_counterexample :
    let i := (Int.castAddHom ℝ).compLeft (Fin 2)
    let hi := isIntegralLattice_intCast 2
    ∃ (σ τ γ : PointedCone ℝ (Fin 2 → ℝ)) (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
      (hγ : γ.IsFaceOf σ) (e₁ e₂ : ToricRay τ → ((Fin 2 → ℤ) →+ ℤ))
      (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (_ : Fintype (ToricRay τ)),
      HasUniquePerpRoot hi hσ hτ e₁ e₂ γ ∧
      ∃ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ ∧ ¬ MemConePerp hi γ (e₂ ρ) ∧
        (∀ t : ℚ, demazureActPoint hσ (ToricRay.faceEmbedding hτ ρ) (hcomp.isDemazureRoot_snd ρ) t
          (distinguishedPoint ℚ hi σ (τ ⊔ γ) (sup_le hτ.le hγ.le)) =
          distinguishedPoint ℚ hi σ (τ ⊔ γ) (sup_le hτ.le hγ.le)) ∧
        ∃ x ∈ zariskiClosure (orbitIdempotents ℚ hcomp γ),
          ∀ t : ℚ, x ≠ demazureActPoint hσ (ToricRay.faceEmbedding hτ ρ)
            (hcomp.isDemazureRoot_snd ρ) t
            (distinguishedPoint ℚ hi σ (τ ⊔ γ) (sup_le hτ.le hγ.le)) := by
  classical
  let _ : Fintype (ToricRay qFst) := ⟨{ray2FstSelf}, fun ρ => by simp [ray2FstSelf_unique ρ]⟩
  set xσ := distinguishedPoint ℚ hi2 qC2 (qFst ⊔ qSnd) (sup_le hFst.le hSnd.le)
  have hfix : ∀ t : ℚ, demazureActPoint hC2 (faceEmbedding hFst ray2FstSelf)
      (hcomp2.isDemazureRoot_snd ray2FstSelf) t xσ = xσ := fun t => toricPoint_ext fun u => by
    rw [demazureActPoint_charMonomial, Finset.sum_eq_single 0]
    · simp [demazureShift_zero]
    · intro m hm hm0; have h0 := dualSemigroup_eval_nonneg hC2 u (faceEmbedding hFst ray2FstSelf)
      have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine mul_eq_zero_of_right _ (distinguishedPoint_charMonomial_of_notMem _ fun hmem => ?_)
      have h0' := mem_dualSemigroupPerp_iff.mp hmem (i2 (Pi.single 1 1))
        (by rw [qFst_sup_qSnd, mem_quadrantCone2_iff]; simp [i2])
      have hu1 := pg_ray2Snd ▸ dualSemigroup_eval_nonneg hC2 u ray2Snd
      rw [hi2.realCharacter_apply, demazureShift_coe _ u (by omega)] at h0'
      have hpos : (0 : ℤ) < u.1 (Pi.single 1 1) + (m : ℤ) := by omega
      exact ne_of_gt (by exact_mod_cast hpos : (0 : ℝ) < ((u.1 (Pi.single 1 1) + m : ℤ) : ℝ))
        (by simpa [vec2] using h0')
    · exact fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  refine ⟨qC2, qFst, qSnd, hC2, hFst, hSnd, _, _, hcomp2, inferInstance, huniq2, ray2FstSelf,
    (rayNotInFace_iff ..).mpr fun h => by
      rw [(primitiveGenerator_faceEmbedding hi2 hC2 hFst ray2FstSelf).symm.trans pg_ray2Fst,
        mem_quadrantRay2Snd_iff] at h; simp at h,
    (huniq2 ray2FstSelf ((rayNotInFace_iff ..).mpr fun h => by
      rw [(primitiveGenerator_faceEmbedding hi2 hC2 hFst ray2FstSelf).symm.trans pg_ray2Fst,
        mem_quadrantRay2Snd_iff] at h; simp at h)).elim And.right fun h =>
      absurd ((memConePerp_iff hi2 qSnd (vec2 (-1) 0)).mpr fun _ hy => by
        simp [realChar_vec2, (mem_quadrantRay2Snd_iff.mp hy).1]) h.1,
    hfix, distinguishedPoint ℚ hi2 qC2 qSnd hSnd.le,
    subset_zariskiClosure _ (distinguishedPoint_mem_orbitIdempotents hcomp2 hSnd huniq2),
    fun t hEq => ?_⟩
  rw [hfix t] at hEq
  let u : dualSemigroup hi2 qC2 := ⟨vec2 1 0, (mem_dualSemigroup hi2 _).mpr fun _ hy => by
    simp [realChar_vec2, (mem_quadrantCone2_iff.mp hy).1]⟩
  have hev := congrArg (fun p : ToricPoint ℚ hi2 qC2 => p (charMonomial ℚ u)) hEq
  rw [distinguishedPoint_charMonomial_of_mem _ (mem_dualSemigroupPerp_iff.mpr fun _ hy => by
        simp [u, realChar_vec2, (mem_quadrantRay2Snd_iff.mp hy).1]),
      distinguishedPoint_charMonomial_of_notMem _ fun h => by
        have h0 := mem_dualSemigroupPerp_iff.mp h (Pi.single 0 1)
          (by rw [qFst_sup_qSnd, mem_quadrantCone2_iff]; simp)
        simp [u, realChar_vec2] at h0] at hev
  exact one_ne_zero hev

/-- Counterexample showing that the full idempotent set $E(M)$ is not invariant under $H_{e_1}$ or
$H_{e_2}$ (so Lemma 8.3 holds specifically for $E(M) \cap \overline{O_\gamma}$, not all of $E(M)$):
on $\mathbb{A}^2$, $x_\tau \in E(M)$ while $H_{e_1}(1) \cdot x_\tau, H_{e_2}(1) \cdot x_\tau \in
O_{\{0\}}$ where $E_{\{0\}} = \emptyset$. -/
theorem lemma_8_3_full_idempotents_counterexample :
    let i := (Int.castAddHom ℝ).compLeft (Fin 2)
    let hi := isIntegralLattice_intCast 2
    ∃ (σ τ γ : PointedCone ℝ (Fin 2 → ℝ)) (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
      (_ : γ.IsFaceOf σ) (e₁ e₂ : ToricRay τ → ((Fin 2 → ℤ) →+ ℤ))
      (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (_ : Fintype (ToricRay τ)),
      HasUniquePerpRoot hi hσ hτ e₁ e₂ γ ∧
      ∃ (x : ToricPoint ℚ hi σ) (ρ : ToricRay τ),
        x ∈ rootIdempotents ℚ hcomp ∧
        demazureActPoint hσ (ToricRay.faceEmbedding hτ ρ) (hcomp.isDemazureRoot_fst ρ) 1 x ∉
          rootIdempotents ℚ hcomp ∧
        demazureActPoint hσ (ToricRay.faceEmbedding hτ ρ) (hcomp.isDemazureRoot_snd ρ) 1 x ∉
          rootIdempotents ℚ hcomp := by
  classical
  let _ : Fintype (ToricRay qFst) := ⟨{ray2FstSelf}, fun ρ => by simp [ray2FstSelf_unique ρ]⟩
  let xτ := distinguishedPoint ℚ hi2 qC2 qFst hFst.le
  have hbot_empty : orbitIdempotents ℚ hcomp2 ⊥ = ∅ := theorem_7_1_part2 hcomp2 hBot2 ⟨ray2FstSelf,
    (rayNotInFace_iff ..).mpr fun h => by
      rw [(primitiveGenerator_faceEmbedding hi2 hC2 hFst ray2FstSelf).symm.trans pg_ray2Fst] at h
      have := congrFun (show i2 (Pi.single 0 1) = 0 by simpa using h) 0; simp [i2] at this,
    Or.inr ⟨(memConePerp_iff ..).mpr fun y hy => by simp [show y = 0 by simpa using hy],
      (memConePerp_iff ..).mpr fun y hy => by simp [show y = 0 by simpa using hy]⟩⟩
  have hact_bot : ∀ {e : (Fin 2 → ℤ) →+ ℤ}
      (he : IsDemazureRoot hi2 hC2 (faceEmbedding hFst ray2FstSelf) e), e (Pi.single 0 1) = -1 →
      demazureActPoint hC2 (faceEmbedding hFst ray2FstSelf) he 1 xτ ∉
        rootIdempotents ℚ hcomp2 := fun {e} he he0 hmem => by
    let y := demazureActPoint hC2 (faceEmbedding hFst ray2FstSelf) he 1 xτ
    have hy : y ∈ torusOrbit ℚ hi2 qC2 ⊥ := mem_torusOrbit_iff.mpr fun u =>
      ⟨fun _ => by
        have h0 := pg_ray2Fst ▸ dualSemigroup_eval_nonneg hC2 u ray2Fst
        let d := (u.1 (Pi.single 0 1)).toNat
        have hd : (d : ℤ) = u.1 (Pi.single 0 1) := Int.toNat_of_nonneg h0
        have hp : primitiveGenerator hi2 hC2 (faceEmbedding hFst ray2FstSelf) = Pi.single 0 1 :=
          pg_ray2Fst
        suffices hyu : y (charMonomial ℚ u) = 1 by rw [hyu]; exact one_ne_zero
        dsimp only [y]; rw [demazureActPoint_charMonomial, hp, Finset.sum_eq_single d]
        · have hsh : demazureShift he u d ∈ dualSemigroupPerp hi2 qC2 qFst :=
            mem_dualSemigroupPerp_iff.mpr fun z hz => by
              rw [show z = z 0 • i2 (Pi.single 0 1) by
                ext j; fin_cases j <;> simp [i2, (mem_quadrantRay2Fst_iff.mp hz).2],
                map_smul, hi2.realCharacter_apply, show (demazureShift he u d).1 (Pi.single 0 1) = 0
                  by rw [demazureShift_coe he u (by rw [hp]; omega)]; simp [he0, ← hd]]; simp
          simp [xτ, distinguishedPoint_charMonomial, hsh, d]
        · intro m hm hne
          refine mul_eq_zero_of_right _ (distinguishedPoint_charMonomial_of_notMem _ fun hsh => ?_)
          have h0' := mem_dualSemigroupPerp_iff.mp hsh (i2 (Pi.single 0 1))
            (by rw [mem_quadrantRay2Fst_iff]; simp [i2])
          have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [hi2.realCharacter_apply, show (demazureShift he u m).1 (Pi.single 0 1) = (d : ℤ) - m
            by rw [demazureShift_coe he u (by rw [hp]; omega)]; simp [he0, ← hd]; ring] at h0'
          exact Int.cast_ne_zero.mpr (by omega) h0'
        · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h,
      fun _ => mem_dualSemigroupPerp_iff.mpr fun z hz => by simp [show z = 0 by simpa using hz]⟩
    have : y ∈ orbitIdempotents ℚ hcomp2 ⊥ :=
      (mem_orbitIdempotents_iff hcomp2).mpr ⟨hy, (mem_rootIdempotents_iff hcomp2).mp hmem⟩
    rwa [hbot_empty] at this
  refine ⟨qC2, qFst, qSnd, hC2, hFst, hSnd, _, _, hcomp2, inferInstance, huniq2, xτ,
    ray2FstSelf, ?_,
    hact_bot (hcomp2.isDemazureRoot_fst ray2FstSelf) (by simp [vec2]),
    hact_bot (hcomp2.isDemazureRoot_snd ray2FstSelf) (by simp [vec2])⟩
  have hx : xτ ∈ orbitIdempotents ℚ hcomp2 qFst := by rw [theorem_7_1_part1 hcomp2 hFst le_rfl]; rfl
  exact (mem_rootIdempotents_iff hcomp2).mpr ((mem_orbitIdempotents_iff hcomp2).mp hx).2

private abbrev N4 := (Fin 2 → ℤ) × (Fin 2 → ℤ)
private abbrev V4 := (Fin 2 → ℝ) × (Fin 2 → ℝ)
private abbrev i4 : N4 →+ V4 := i2.prodMap i2
private lemma hi4 : IsIntegralLattice i4 := hi2.prod hi2
private noncomputable abbrev σ4 : PointedCone ℝ V4 := Submodule.prod qC2 qC2
private noncomputable abbrev τ4 : PointedCone ℝ V4 := Submodule.prod qC2 ⊥
private noncomputable abbrev γ4 : PointedCone ℝ V4 := Submodule.prod ⊥ qSnd
private lemma hσ4 : IsToricCone i4 σ4 := hC2.prod hC2
private lemma hτ4 : τ4.IsFaceOf σ4 := .prod (.refl _) hBot2
private lemma hγ4 : γ4.IsFaceOf σ4 := .prod hBot2 hSnd
private lemma salient_bot2 : ((⊥ : PointedCone ℝ (Fin 2 → ℝ)) : ConvexCone ℝ (Fin 2 → ℝ)).Salient :=
  fun _ hx hne => absurd (by simpa using hx) hne
private def vec4 (a b c d : ℤ) : N4 →+ ℤ :=
  ⟨⟨fun v => a * v.1 0 + b * v.1 1 + c * v.2 0 + d * v.2 1, by simp⟩, fun _ _ => by simp; ring⟩
private lemma realChar_vec4 (a b c d : ℤ) (x : V4) :
    hi4.realCharacter (vec4 a b c d) x =
      (a : ℝ) * x.1 0 + (b : ℝ) * x.1 1 + (c : ℝ) * x.2 0 + (d : ℝ) * x.2 1 := by
  conv_lhs => rw [show x = x.1 0 • i4 (Pi.single 0 1, 0) + x.1 1 • i4 (Pi.single 1 1, 0) +
      x.2 0 • i4 (0, Pi.single 0 1) + x.2 1 • i4 (0, Pi.single 1 1) by
    apply Prod.ext <;> (ext j; fin_cases j <;> simp [i4, i2])]
  simp only [map_add, map_smul, hi4.realCharacter_apply, vec4, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply]
  push_cast; ring
private noncomputable def ray4τ0 : ToricRay τ4 := ToricRay.prodInl salient_bot2 ray2Fst
private noncomputable def ray4τ1 : ToricRay τ4 := ToricRay.prodInl salient_bot2 ray2Snd
private lemma ray4τ_ne : ray4τ0 ≠ ray4τ1 := fun h => by
  have hc := congrArg ToricRay.toPointedCone h
  simp only [ray4τ0, ray4τ1, ToricRay.toPointedCone_prodInl, ray2Fst, ray2Snd,
    ToricRay.toPointedCone_faceEmbedding] at hc
  have hm : ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈
      Submodule.prod qSnd (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
    hc ▸ ⟨mem_quadrantRay2Fst_iff.mpr (by simp), rfl⟩
  have := mem_quadrantRay2Snd_iff.mp hm.1; simp at this
private lemma ray4τ_eq_or (ρ : ToricRay τ4) : ρ = ray4τ0 ∨ ρ = ray4τ1 := by
  have heq := (ToricRay.prodSplit salient_quadrantCone2 salient_bot2).symm_apply_apply ρ
  cases h : ToricRay.prodSplit salient_quadrantCone2 salient_bot2 ρ with
  | inl r => rw [h, ToricRay.prodSplit_symm_inl] at heq
             rcases ray2_eq_or r with rfl | rfl <;> simp [heq.symm, ray4τ0, ray4τ1]
  | inr r => exact absurd ((le_antisymm r.1.isFaceOf.le bot_le) ▸ r.2) finrank_span_bot_ne_one
private lemma ray4σ_eq (ρ : ToricRay σ4) :
    ρ = ToricRay.prodInl salient_quadrantCone2 ray2Fst ∨
    ρ = ToricRay.prodInl salient_quadrantCone2 ray2Snd ∨
    ρ = ToricRay.prodInr salient_quadrantCone2 ray2Fst ∨
    ρ = ToricRay.prodInr salient_quadrantCone2 ray2Snd := by
  have heq := (ToricRay.prodSplit salient_quadrantCone2 salient_quadrantCone2).symm_apply_apply ρ
  cases h : ToricRay.prodSplit salient_quadrantCone2 salient_quadrantCone2 ρ with
  | inl r =>
    rw [h, ToricRay.prodSplit_symm_inl] at heq
    rcases ray2_eq_or r with rfl | rfl <;> simp [heq.symm]
  | inr r =>
    rw [h, ToricRay.prodSplit_symm_inr] at heq
    rcases ray2_eq_or r with rfl | rfl <;> simp [heq.symm]

/-- Counterexample showing that for a non-active root monoid (where
$\{e_2^{(\rho)} - e_1^{(\rho)}\}$ are $\mathbb{Z}$-linearly dependent), $E_\gamma$ is strictly
larger than the conjugation subtorus orbit $T_{\mathrm{conj}} \cdot x_\gamma$: on the
$\mathbb{A}^4$ root monoid with $e_2^{(\rho_0)} - e_1^{(\rho_0)} = (0,0,1,2)$,
$e_2^{(\rho_1)} - e_1^{(\rho_1)} = (0,0,2,4)$, and $\gamma = \mathrm{cone}(p_4)$, the point
$(1, 2, 1, 0)$ lies in $E_\gamma \setminus T_{\mathrm{conj}} \cdot x_\gamma$. -/
theorem theorem_8_1_part2_nonactive_counterexample :
    let i := ((Int.castAddHom ℝ).compLeft (Fin 2)).prodMap ((Int.castAddHom ℝ).compLeft (Fin 2))
    let hi := (isIntegralLattice_intCast 2).prod (isIntegralLattice_intCast 2)
    ∃ (σ τ γ : PointedCone ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (hσ : IsToricCone i σ)
      (hτ : τ.IsFaceOf σ) (hγ : γ.IsFaceOf σ)
      (e₁ e₂ : ToricRay τ → (((Fin 2 → ℤ) × (Fin 2 → ℤ)) →+ ℤ))
      (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (_ : Fintype (ToricRay τ)),
      HasUniquePerpRoot hi hσ hτ e₁ e₂ γ ∧
      ∃ x ∈ orbitIdempotents ℚ hcomp γ,
        x ∉ {y | ∃ t ∈ conjSubtorus ℚ hcomp,
          y = torusActPoint t (distinguishedPoint ℚ hi σ γ hγ.le)} := by
  classical
  let _ : Fintype (ToricRay τ4) :=
    ⟨{ray4τ0, ray4τ1}, fun ρ => by rcases ray4τ_eq_or ρ with rfl | rfl <;> simp⟩
  let e₁ : ToricRay τ4 → (N4 →+ ℤ) :=
    fun ρ => if ρ = ray4τ0 then vec4 (-1) 0 0 0 else vec4 0 (-1) 1 0
  let e₂ : ToricRay τ4 → (N4 →+ ℤ) :=
    fun ρ => if ρ = ray4τ0 then vec4 (-1) 0 1 2 else vec4 0 (-1) 3 4
  let p0 : N4 := (Pi.single 0 1, 0); let p1 : N4 := (Pi.single 1 1, 0)
  have hfe : ∀ r : ToricRay qC2, faceEmbedding hτ4 (ToricRay.prodInl salient_bot2 r) =
      ToricRay.prodInl salient_quadrantCone2 r := fun _ =>
    ToricRay.toPointedCone_injective
      (by simp [ToricRay.toPointedCone_faceEmbedding, ToricRay.toPointedCone_prodInl])
  have pgl0 : primitiveGenerator hi4 hσ4 (ToricRay.prodInl salient_quadrantCone2 ray2Fst) = p0 :=
    ((isPrim_ray2Fst.prodInl salient_quadrantCone2).eq_primitiveGenerator hi4 hσ4).symm
  have pgl1 : primitiveGenerator hi4 hσ4 (ToricRay.prodInl salient_quadrantCone2 ray2Snd) = p1 :=
    ((isPrim_ray2Snd.prodInl salient_quadrantCone2).eq_primitiveGenerator hi4 hσ4).symm
  have pgr0 : primitiveGenerator hi4 hσ4
      (ToricRay.prodInr salient_quadrantCone2 ray2Fst) = (0, Pi.single 0 1) :=
    ((isPrim_ray2Fst.prodInr salient_quadrantCone2).eq_primitiveGenerator hi4 hσ4).symm
  have pgr1 : primitiveGenerator hi4 hσ4
      (ToricRay.prodInr salient_quadrantCone2 ray2Snd) = (0, Pi.single 1 1) :=
    ((isPrim_ray2Snd.prodInr salient_quadrantCone2).eq_primitiveGenerator hi4 hσ4).symm
  have hp0 : primitiveGenerator hi4 (hσ4.of_isFaceOf hτ4) ray4τ0 = p0 :=
    (primitiveGenerator_faceEmbedding hi4 hσ4 hτ4 ray4τ0).symm.trans (by rw [ray4τ0, hfe, pgl0])
  have hp1 : primitiveGenerator hi4 (hσ4.of_isFaceOf hτ4) ray4τ1 = p1 :=
    (primitiveGenerator_faceEmbedding hi4 hσ4 hτ4 ray4τ1).symm.trans (by rw [ray4τ1, hfe, pgl1])
  have hdem0 : ∀ {c d : ℤ}, 0 ≤ c → 0 ≤ d →
      IsDemazureRoot hi4 hσ4 (faceEmbedding hτ4 ray4τ0) (vec4 (-1) 0 c d) := fun hc hd => by
    rw [ray4τ0, hfe, isDemazureRoot_iff]; refine ⟨by simp [pgl0, p0, vec4], fun ρ' hne => ?_⟩
    rcases ray4σ_eq ρ' with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [pgl1, p1, vec4]
    · simpa [pgr0, vec4] using hc
    · simpa [pgr1, vec4] using hd
  have hdem1 : ∀ {c d : ℤ}, 0 ≤ c → 0 ≤ d →
      IsDemazureRoot hi4 hσ4 (faceEmbedding hτ4 ray4τ1) (vec4 0 (-1) c d) := fun hc hd => by
    rw [ray4τ1, hfe, isDemazureRoot_iff]; refine ⟨by simp [pgl1, p1, vec4], fun ρ' hne => ?_⟩
    rcases ray4σ_eq ρ' with rfl | rfl | rfl | rfl
    · simp [pgl0, p0, vec4]
    · exact absurd rfl hne
    · simpa [pgr0, vec4] using hc
    · simpa [pgr1, vec4] using hd
  have hcomp4 : IsCompatibleRootFamily hi4 hσ4 hτ4 e₁ e₂ :=
    ⟨fun ρ => by
        rcases ray4τ_eq_or ρ with rfl | rfl
        · simpa [e₁] using hdem0 le_rfl le_rfl
        · simpa [e₁, ray4τ_ne.symm] using hdem1 (by decide) le_rfl,
      fun ρ => by
        rcases ray4τ_eq_or ρ with rfl | rfl
        · simpa [e₂] using hdem0 (by decide) (by decide)
        · simpa [e₂, ray4τ_ne.symm] using hdem1 (by decide) (by decide),
      fun ρ ρ' h => by
        rcases ray4τ_eq_or ρ with rfl | rfl <;> rcases ray4τ_eq_or ρ' with rfl | rfl
        · exact absurd rfl h
        · simp [hp1, p1, e₁, vec4]
        · simp [hp0, p0, e₁, ray4τ_ne.symm, vec4]
        · exact absurd rfl h,
      fun ρ ρ' h => by
        rcases ray4τ_eq_or ρ with rfl | rfl <;> rcases ray4τ_eq_or ρ' with rfl | rfl
        · exact absurd rfl h
        · simp [hp1, p1, e₂, vec4]
        · simp [hp0, p0, e₂, ray4τ_ne.symm, vec4]
        · exact absurd rfl h⟩
  have huniq4 : HasUniquePerpRoot hi4 hσ4 hτ4 e₁ e₂ γ4 := fun ρ _ => Or.inl <| by
    rcases ray4τ_eq_or ρ with rfl | rfl
    · refine ⟨(memConePerp_iff ..).mpr fun ⟨y₁, y₂⟩ ⟨hy₁, _⟩ => by
        simp [show y₁ = 0 by simpa using hy₁, e₁, realChar_vec4], fun h => by
        have h0 := (memConePerp_iff hi4 γ4 _).mp h (0, Pi.single 1 1)
          ⟨rfl, mem_quadrantRay2Snd_iff.mpr (by simp)⟩
        simp [e₂, realChar_vec4] at h0⟩
    · refine ⟨(memConePerp_iff ..).mpr fun ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ => by
        have hy₂0 : y₂ 0 = 0 := (mem_quadrantRay2Snd_iff.mp hy₂).1
        simp [show y₁ = 0 by simpa using hy₁, hy₂0, e₁, ray4τ_ne.symm, realChar_vec4], fun h => by
        have h0 := (memConePerp_iff hi4 γ4 _).mp h (0, Pi.single 1 1)
          ⟨rfl, mem_quadrantRay2Snd_iff.mpr (by simp)⟩
        simp [e₂, ray4τ_ne.symm, realChar_vec4] at h0⟩
  let g1 := oneParamSubgroup ℚ p1 (Units.mk0 2 two_ne_zero)
  refine ⟨σ4, τ4, γ4, hσ4, hτ4, hγ4, e₁, e₂, hcomp4, inferInstance, huniq4,
    torusActPoint g1 (distinguishedPoint ℚ hi4 σ4 γ4 hγ4.le), ?_, ?_⟩
  · rw [lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit hcomp4 hγ4 huniq4]
    refine ⟨g1, ?_, rfl⟩
    rw [faceSubtorus_def]
    exact Subgroup.subset_closure ⟨ray4τ1, Units.mk0 2 two_ne_zero, by simp [g1, hp1]⟩
  · rintro ⟨_, ⟨t, rfl⟩, hEq⟩
    let u0 : dualSemigroup hi4 σ4 := ⟨vec4 1 0 0 0, (mem_dualSemigroup hi4 _).mpr fun _ hx => by
      simp [realChar_vec4, (mem_quadrantCone2_iff.mp hx.1).1]⟩
    let u1 : dualSemigroup hi4 σ4 := ⟨vec4 0 1 0 0, (mem_dualSemigroup hi4 _).mpr fun _ hx => by
      simp [realChar_vec4, (mem_quadrantCone2_iff.mp hx.1).2]⟩
    have huγ : ∀ u : dualSemigroup hi4 σ4, u = u0 ∨ u = u1 → u ∈ dualSemigroupPerp hi4 σ4 γ4 := by
      rintro u (rfl | rfl) <;> exact mem_dualSemigroupPerp_iff.mpr fun x hx => by
        simp [u0, u1, realChar_vec4, show x.1 = 0 by simpa using hx.1]
    have hdiff : rootCharDiff hcomp4 ray4τ1 =
        rootCharDiff hcomp4 ray4τ0 + rootCharDiff hcomp4 ray4τ0 := by
      apply Subtype.ext; apply Subtype.ext; ext ⟨v₁, v₂⟩
      have h1 := congrArg (fun f : N4 →+ ℤ => f (v₁, v₂)) (rootCharDiff_coe hcomp4 ray4τ1)
      have h0 := congrArg (fun f : N4 →+ ℤ => f (v₁, v₂)) (rootCharDiff_coe hcomp4 ray4τ0)
      change (rootCharDiff hcomp4 ray4τ1).1.1 (v₁, v₂) =
        (rootCharDiff hcomp4 ray4τ0).1.1 (v₁, v₂) + (rootCharDiff hcomp4 ray4τ0).1.1 (v₁, v₂)
      rw [h1, h0]; simp [e₁, e₂, ray4τ_ne.symm, vec4]; ring
    have hev : ∀ u : dualSemigroup hi4 σ4, u = u0 ∨ u = u1 → (g1 (Multiplicative.ofAdd u.1) : ℚ) =
        ((t (Multiplicative.ofAdd (rootCharDiff hcomp4 ray4τ0))) ^ (u.1 p0) *
         (t (Multiplicative.ofAdd (rootCharDiff hcomp4 ray4τ1))) ^ (u.1 p1) : ℚˣ) := fun u hu => by
      have h := congrArg (fun p : ToricPoint ℚ hi4 σ4 => p (charMonomial ℚ u)) hEq
      rw [torusActPoint_charMonomial, torusActPoint_charMonomial,
        distinguishedPoint_charMonomial_of_mem hγ4.le (huγ u hu), mul_one, mul_one] at h
      simp only [MonoidHom.coe_mk, OneHom.coe_mk] at h
      rw [h, show (Finset.univ : Finset (ToricRay τ4)) = {ray4τ0, ray4τ1} from rfl,
        Finset.prod_pair ray4τ_ne]; simp [hp0, hp1, oneParamSubgroup_apply]
    have hc0 : (t (Multiplicative.ofAdd (rootCharDiff hcomp4 ray4τ0)) : ℚ) = 1 := by
      have h := hev u0 (Or.inl rfl)
      simp [g1, oneParamSubgroup_apply, u0, p0, p1, vec4] at h
      exact h.symm
    have h1 := hev u1 (Or.inr rfl); rw [hdiff, ofAdd_add, map_mul] at h1
    simp [g1, oneParamSubgroup_apply, u1, p0, p1, vec4, hc0] at h1
end Section8Counterexamples

end Papers.arxiv_2510_16638
