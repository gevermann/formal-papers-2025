module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.Coboundary
public import Papers.arxiv_2510_15546.Coloring

import Mathlib.Tactic.FinCases

/-!
# Canonical Color-Ordered Cochains and Unitary Equivalence

Formalizes Section 5 (`def:canonical-basis`, `thm:unitary-color`, `rem:unitary-correction`,
Examples 1–3, and `fig:color-triangle`) of Ennaceur and Jadlaoui (`arXiv:2510.15546`):
canonical color-ordered representatives `canonRep`, the canonical-basis Hilbert space
`CanonicalL2Cochain`, canonical-basis coboundary/codifferential/Hodge operators, the unitary
equivalence `colorUnitary`, weight and normalized-block intertwining, quadratic-form transfer
helpers, the structural obstruction to intertwining with `symCoboundary`, and concrete
three-color, bipartite, and vanishing-degree witnesses. All declarations live in
`namespace Papers.arxiv_2510_15546`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open scoped ENNReal InnerProductSpace

/-! ### 1. Canonical color-ordered representatives (`def:canonical-basis`) -/

section CanonicalRep
variable {V C : Type*} {G : SimpleGraph V} [LinearOrder C]

/-- Canonical color-sorted representative of an ordered `k`-clique `x` (`def:canonical-basis`). -/
def canonOrderedClique (c : G.Coloring C) {k : ℕ} (x : OrderedClique G k) : OrderedClique G k :=
  x.permute (sortPerm (c ∘ x.1))

theorem canonOrderedClique_def (c : G.Coloring C) {k : ℕ} (x : OrderedClique G k) :
    canonOrderedClique c x = x.permute (sortPerm (c ∘ x.1)) := rfl

theorem strictMono_comp_canonOrderedClique (c : G.Coloring C) {k : ℕ} (x : OrderedClique G k) :
    StrictMono (c ∘ (canonOrderedClique c x).1) :=
  strictMono_comp_sortPerm (coloring_injective_on_clique c x.2)

@[simp] theorem canonOrderedClique_toUnoriented (c : G.Coloring C) {k : ℕ}
    (x : OrderedClique G k) : (canonOrderedClique c x).toUnoriented = x.toUnoriented :=
  OrderedClique.toUnoriented_permute x _

@[simp] theorem canonOrderedClique_permute (c : G.Coloring C) {k : ℕ} (x : OrderedClique G k)
    (π : Equiv.Perm (Fin (k + 1))) :
    canonOrderedClique c (x.permute π) = canonOrderedClique c x := by
  ext i; exact congr_fun (comp_perm_comp_sortPerm x.1 (coloring_injective_on_clique c x.2) π) i

theorem canonOrderedClique_eq_of_toUnoriented_eq (c : G.Coloring C) {k : ℕ}
    {x y : OrderedClique G k} (h : y.toUnoriented = x.toUnoriented) :
    canonOrderedClique c y = canonOrderedClique c x := by
  obtain ⟨π, rfl⟩ := OrderedClique.toUnoriented_eq_iff_exists_perm.mp h
  exact canonOrderedClique_permute c x π

theorem canonOrderedClique_eq_self_of_strictMono (c : G.Coloring C) {k : ℕ}
    {x : OrderedClique G k} (hx : StrictMono (c ∘ x.1)) : canonOrderedClique c x = x := by
  rw [canonOrderedClique_def, sortPerm_of_strictMono hx, OrderedClique.permute_one]

/-- Canonical color-ordered representative `\sigma_{\mathrm{can}}` (`def:canonical-basis`). -/
noncomputable def canonRep (c : G.Coloring C) {k : ℕ} (s : UnorientedSimplex G k) :
    OrderedClique G k :=
  canonOrderedClique c (OrderedClique.toUnoriented_surjective G k s).choose

@[simp] theorem canonRep_toUnoriented (c : G.Coloring C) {k : ℕ} (s : UnorientedSimplex G k) :
    (canonRep c s).toUnoriented = s :=
  (canonOrderedClique_toUnoriented c _).trans
    (OrderedClique.toUnoriented_surjective G k s).choose_spec

@[simp] theorem canonRep_toUnoriented_eq (c : G.Coloring C) {k : ℕ} (x : OrderedClique G k) :
    canonRep c x.toUnoriented = canonOrderedClique c x :=
  canonOrderedClique_eq_of_toUnoriented_eq c
    (OrderedClique.toUnoriented_surjective G k x.toUnoriented).choose_spec

theorem strictMono_comp_canonRep (c : G.Coloring C) {k : ℕ} (s : UnorientedSimplex G k) :
    StrictMono (c ∘ (canonRep c s).1) := strictMono_comp_canonOrderedClique c _

theorem canonRep_injective (c : G.Coloring C) (k : ℕ) :
    Function.Injective (canonRep c (k := k)) := fun s t h ↦ by
  rw [← canonRep_toUnoriented c s, ← canonRep_toUnoriented c t, h]

theorem eq_canonRep_iff (c : G.Coloring C) {k : ℕ} {s : UnorientedSimplex G k}
    {y : OrderedClique G k} :
    y = canonRep c s ↔ y.toUnoriented = s ∧ StrictMono (c ∘ y.1) :=
  ⟨by rintro rfl; exact ⟨canonRep_toUnoriented c s, strictMono_comp_canonRep c s⟩,
   by rintro ⟨rfl, hy⟩
      rw [canonRep_toUnoriented_eq, canonOrderedClique_eq_self_of_strictMono c hy]⟩

/-- Every face of `canonRep c s` is strictly color-increasing (`def:canonical-basis`). -/
theorem face_canonRep_eq (c : G.Coloring C) {k : ℕ} (s : UnorientedSimplex G (k + 1))
    (i : Fin (k + 2)) :
    (canonRep c s).face i = canonRep c ((canonRep c s).face i).toUnoriented :=
  (@canonOrderedClique_eq_self_of_strictMono V C G _ c k ((canonRep c s).face i)
    ((strictMono_comp_canonRep c s).comp (Fin.strictMono_succAbove i))).symm.trans
    (canonRep_toUnoriented_eq c ((canonRep c s).face i)).symm

theorem isSkewCochain_apply_canonRep {k : ℕ} (c : G.Coloring C) {f : OrderedClique G k → ℂ}
    (hf : IsSkewCochain G k f) (x : OrderedClique G k) :
    f (canonRep c x.toUnoriented) = ((colorSign (c ∘ x.1) : ℤ) : ℂ) * f x := by
  rw [canonRep_toUnoriented_eq, canonOrderedClique_def, hf x _, colorSign_def]

theorem isSkewCochain_apply_eq_colorSign_mul_canonRep {k : ℕ} (c : G.Coloring C)
    {f : OrderedClique G k → ℂ} (hf : IsSkewCochain G k f) (x : OrderedClique G k) :
    f x = ((colorSign (c ∘ x.1) : ℤ) : ℂ) * f (canonRep c x.toUnoriented) := by
  have hx : x = (canonRep c x.toUnoriented).permute (sortPerm (c ∘ x.1))⁻¹ := by
    rw [canonRep_toUnoriented_eq, canonOrderedClique_def, OrderedClique.permute_permute,
      mul_inv_cancel, OrderedClique.permute_one]
  calc f x = f ((canonRep c x.toUnoriented).permute (sortPerm (c ∘ x.1))⁻¹) :=
        congrArg f hx
    _ = ((Equiv.Perm.sign (sortPerm (c ∘ x.1))⁻¹ : ℤ) : ℂ) * f (canonRep c x.toUnoriented) :=
        hf _ _
    _ = ((colorSign (c ∘ x.1) : ℤ) : ℂ) * f (canonRep c x.toUnoriented) := by
        rw [map_inv, Int.units_inv_eq_self, colorSign_def]

private lemma fiber_symm_eq {k : ℕ} {x s t : OrderedClique G k} (hst : s = t)
    (hx : x.toUnoriented = s.toUnoriented) (hy : x.toUnoriented = t.toUnoriented) :
    (orderedCliqueFiberEquiv s).symm ⟨x, hx⟩ = (orderedCliqueFiberEquiv t).symm ⟨x, hy⟩ := by
  subst hst; rfl

/-- Product decomposition of `OrderedClique G k` over `UnorientedSimplex G k` and `Perm`. -/
noncomputable def orderedCliqueEquivProd (c : G.Coloring C) (k : ℕ) :
    OrderedClique G k ≃ UnorientedSimplex G k × Equiv.Perm (Fin (k + 1)) where
  toFun x := (x.toUnoriented, (orderedCliqueFiberEquiv (canonRep c x.toUnoriented)).symm
    ⟨x, (canonRep_toUnoriented c x.toUnoriented).symm⟩)
  invFun p := (canonRep c p.1).permute p.2
  left_inv x := congr_arg Subtype.val
    ((orderedCliqueFiberEquiv (canonRep c x.toUnoriented)).apply_symm_apply
      ⟨x, (canonRep_toUnoriented c x.toUnoriented).symm⟩)
  right_inv p := by
    have hx : ((canonRep c p.1).permute p.2).toUnoriented = p.1 := by simp
    refine Prod.ext hx ?_
    change (orderedCliqueFiberEquiv (canonRep c ((canonRep c p.1).permute p.2).toUnoriented)).symm
      ⟨(canonRep c p.1).permute p.2, _⟩ = p.2
    rw [fiber_symm_eq (congrArg (canonRep c) hx) _
      (OrderedClique.toUnoriented_permute (canonRep c p.1) p.2)]
    exact (orderedCliqueFiberEquiv (canonRep c p.1)).symm_apply_apply p.2

private lemma hasSum_fst_prod {α β E : Type*} [Fintype β] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {g : α → E} {L : E} (hg : HasSum g L) :
    HasSum (fun p : α × β ↦ g p.1) (Fintype.card β • L) := by
  classical
  have hsum : ∀ b : β, HasSum (fun p : α × β ↦ if p.2 = b then g p.1 else 0) L := fun b ↦
    (Function.Injective.hasSum_iff (f := fun p : α × β ↦ if p.2 = b then g p.1 else 0)
      (g := fun a : α ↦ (a, b)) (fun _ _ h ↦ (Prod.ext_iff.mp h).1) fun p hp ↦ by
        simp only [Set.mem_range, not_exists] at hp
        have hne : p.2 ≠ b := fun h ↦ hp p.1 (Prod.ext rfl h.symm); simp [hne]).mp
      (by convert hg using 1; ext a; simp)
  simpa [Finset.sum_const, Finset.card_univ] using
    hasSum_sum (s := (Finset.univ : Finset β)) fun b _ ↦ hsum b

private lemma tsum_orderedClique_eq_inv_smul_unoriented {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c : G.Coloring C) {k : ℕ}
    {ψ : OrderedClique G k → E} {φ : UnorientedSimplex G k → E}
    (hconst : ∀ s (π : Equiv.Perm (Fin (k + 1))), ψ ((canonRep c s).permute π) = φ s) :
    ((k + 1).factorial : ℝ)⁻¹ • ∑' x, ψ x = ∑' s, φ s := by
  classical
  let e := orderedCliqueEquivProd c k
  have hcomp : ψ ∘ e.symm = fun p : UnorientedSimplex G k × Equiv.Perm (Fin (k + 1)) ↦ φ p.1 :=
    funext fun p ↦ hconst p.1 p.2
  by_cases hφ : Summable φ
  · have hsum : HasSum (fun p : UnorientedSimplex G k × Equiv.Perm (Fin (k + 1)) ↦ φ p.1)
        ((k + 1).factorial • ∑' s, φ s) := by
      simpa [Fintype.card_perm, Fintype.card_fin] using
        hasSum_fst_prod (β := Equiv.Perm (Fin (k + 1))) hφ.hasSum
    rw [← Equiv.tsum_eq e.symm ψ, show (∑' p, ψ (e.symm p)) = ∑' p, (ψ ∘ e.symm) p from rfl,
      hcomp, hsum.tsum_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', one_smul]
  · have hψ : ¬ Summable ψ := fun hs ↦ hφ <| by
      rw [← e.symm.summable_iff, hcomp] at hs
      have hinj : Function.Injective
          (fun s : UnorientedSimplex G k ↦ (s, (1 : Equiv.Perm (Fin (k + 1))))) :=
        fun _ _ h ↦ (Prod.ext_iff.mp h).1
      exact hs.comp_injective hinj
    rw [tsum_eq_zero_of_not_summable hφ, tsum_eq_zero_of_not_summable hψ, smul_zero]

end CanonicalRep

/-! ### 2. Canonical-basis Hilbert space `\ell^2_{\mathrm{can}}(m_k)` -/

noncomputable section CanonicalHilbertSpace
variable {V : Type*} {n : ℕ}

/-- Unweighted `ℓ²` space on unoriented `k`-simplices of `G`. -/
abbrev UnweightedCanonicalL2 (G : SimpleGraph V) (k : ℕ) : Type _ :=
  lp (fun _ : UnorientedSimplex G k ↦ ℂ) 2

/-- Weighted Hilbert space `\ell^2_{\mathrm{can}}(m_k)` (`def:canonical-basis`). -/
@[ext] structure CanonicalL2Cochain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) where
  /-- Underlying normalized `ℓ²` sequence on unoriented `k`-simplices. -/
  toLp : UnweightedCanonicalL2 S.graph.toSimpleGraph k

namespace CanonicalL2Cochain
variable {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}

instance instZero : Zero (CanonicalL2Cochain S k hk) := ⟨⟨0⟩⟩
instance instAdd : Add (CanonicalL2Cochain S k hk) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
instance instNeg : Neg (CanonicalL2Cochain S k hk) := ⟨fun f ↦ ⟨-f.1⟩⟩
instance instSub : Sub (CanonicalL2Cochain S k hk) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
instance instSMulNat : SMul ℕ (CanonicalL2Cochain S k hk) := ⟨fun m f ↦ ⟨m • f.1⟩⟩
instance instSMulInt : SMul ℤ (CanonicalL2Cochain S k hk) := ⟨fun m f ↦ ⟨m • f.1⟩⟩
instance instSMulComplex : SMul ℂ (CanonicalL2Cochain S k hk) := ⟨fun c f ↦ ⟨c • f.1⟩⟩
@[simp] theorem toLp_zero : (0 : CanonicalL2Cochain S k hk).toLp = 0 := rfl
@[simp] theorem toLp_add (f g : CanonicalL2Cochain S k hk) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_neg (f : CanonicalL2Cochain S k hk) : (-f).toLp = -f.toLp := rfl
@[simp] theorem toLp_sub (f g : CanonicalL2Cochain S k hk) : (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul (c : ℂ) (f : CanonicalL2Cochain S k hk) :
    (c • f).toLp = c • f.toLp := rfl
instance instAddCommGroup : AddCommGroup (CanonicalL2Cochain S k hk) :=
  Function.Injective.addCommGroup toLp (fun _ _ ↦ CanonicalL2Cochain.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive equivalence between `CanonicalL2Cochain` and `UnweightedCanonicalL2`. -/
def toLpAddEquiv : CanonicalL2Cochain S k hk ≃+ UnweightedCanonicalL2 S.graph.toSimpleGraph k :=
  ⟨⟨toLp, fun u ↦ ⟨u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

instance instNormedAddCommGroup : NormedAddCommGroup (CanonicalL2Cochain S k hk) :=
  NormedAddCommGroup.induced (CanonicalL2Cochain S k hk)
    (UnweightedCanonicalL2 S.graph.toSimpleGraph k) toLpAddEquiv toLpAddEquiv.injective
instance instModule : Module ℂ (CanonicalL2Cochain S k hk) :=
  Function.Injective.module ℂ toLpAddEquiv.toAddMonoidHom toLpAddEquiv.injective fun _ _ ↦ rfl
instance instInner : Inner ℂ (CanonicalL2Cochain S k hk) := ⟨fun f g ↦ ⟪f.toLp, g.toLp⟫_ℂ⟩
instance instInnerProductSpace : InnerProductSpace ℂ (CanonicalL2Cochain S k hk) where
  norm_smul_le c f := norm_smul_le c f.toLp
  norm_sq_eq_re_inner f := (inner_self_eq_norm_sq (𝕜 := ℂ) f.toLp).symm
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) f.toLp g.toLp
  add_left f g h := InnerProductSpace.add_left (𝕜 := ℂ) f.toLp g.toLp h.toLp
  smul_left f g c := InnerProductSpace.smul_left f.toLp g.toLp c
instance instCompleteSpace : CompleteSpace (CanonicalL2Cochain S k hk) :=
  (IsUniformInducing.completeSpace_congr ⟨rfl⟩ toLpAddEquiv.surjective).mpr inferInstance

/-- Underlying function on unoriented `k`-simplices of `f ∈ \ell^2_{\mathrm{can}}(m_k)`. -/
def toCochain (f : CanonicalL2Cochain S k hk) (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    ℂ := f.toLp s / (Real.sqrt (S.weightOnUnoriented s) : ℂ)
theorem toCochain_def (f : CanonicalL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    f.toCochain s = f.toLp s / (Real.sqrt (S.weightOnUnoriented s) : ℂ) := rfl
@[simp] theorem toCochain_zero (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (0 : CanonicalL2Cochain S k hk).toCochain s = 0 := by simp [toCochain]
@[simp] theorem toCochain_add (f g : CanonicalL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (f + g).toCochain s = f.toCochain s + g.toCochain s := by simp [toCochain, add_div]
@[simp] theorem toCochain_sub (f g : CanonicalL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (f - g).toCochain s = f.toCochain s - g.toCochain s := by simp [toCochain, sub_div]
@[simp] theorem toCochain_smul (c : ℂ) (f : CanonicalL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (c • f).toCochain s = c * f.toCochain s := by simp [toCochain, mul_div_assoc]
end CanonicalL2Cochain

/-- Unitary multiplication isomorphism `M_k^{-1/2} : \ell^2 \to \ell^2_{\mathrm{can}}(m_k)`. -/
def unweightedToCanonicalEquiv (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    UnweightedCanonicalL2 S.graph.toSimpleGraph k ≃ₗᵢ[ℂ] CanonicalL2Cochain S k hk where
  toFun u := ⟨u⟩; invFun f := f.toLp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

section CanonicalL2Properties
variable {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}

@[simp] theorem unweightedToCanonicalEquiv_toCochain
    (u : UnweightedCanonicalL2 S.graph.toSimpleGraph k)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (unweightedToCanonicalEquiv S k hk u).toCochain s =
      u s / (Real.sqrt (S.weightOnUnoriented s) : ℂ) := rfl

theorem sqrt_weightOnUnoriented_pos (S : WeightedFlagComplex V n) (hk : k ≤ n)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    0 < Real.sqrt (S.weightOnUnoriented s) := Real.sqrt_pos.mpr (S.weightOnUnoriented_pos hk s)

theorem toLp_apply_eq_sqrt_mul_toCochain (f : CanonicalL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    f.toLp s = (Real.sqrt (S.weightOnUnoriented s) : ℂ) * f.toCochain s :=
  (mul_div_cancel₀ _ <| Complex.ofReal_ne_zero.mpr (sqrt_weightOnUnoriented_pos S hk s).ne').symm

/-- Weighted inner product formula on `\ell^2_{\mathrm{can}}(m_k)` (`def:canonical-basis`). -/
theorem canonicalL2_inner_eq_tsum (f g : CanonicalL2Cochain S k hk) :
    ⟪f, g⟫_ℂ = ∑' s : UnorientedSimplex S.graph.toSimpleGraph k,
      (S.weightOnUnoriented s : ℂ) * star (f.toCochain s) * g.toCochain s := by
  change (∑' s, ⟪f.toLp s, g.toLp s⟫_ℂ) = _; refine tsum_congr fun s ↦ ?_
  have hsq : (Real.sqrt (S.weightOnUnoriented s) : ℂ) *
      (Real.sqrt (S.weightOnUnoriented s) : ℂ) = (S.weightOnUnoriented s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (S.weightOnUnoriented_pos hk s).le]
  rw [toLp_apply_eq_sqrt_mul_toCochain f s, toLp_apply_eq_sqrt_mul_toCochain g s]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
  linear_combination ((starRingEnd ℂ) (f.toCochain s) * g.toCochain s) * hsq

theorem canonicalL2_norm_sq_eq_tsum (f : CanonicalL2Cochain S k hk) :
    ‖f‖ ^ 2 = ∑' s : UnorientedSimplex S.graph.toSimpleGraph k,
      S.weightOnUnoriented s * ‖f.toCochain s‖ ^ 2 := by
  have hlp : ‖f‖ ^ 2 = ∑' s : UnorientedSimplex S.graph.toSimpleGraph k, ‖f.toLp s‖ ^ 2 := by
    change ‖f.toLp‖ ^ 2 = _
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f.toLp
  rw [hlp]; refine tsum_congr fun s ↦ ?_
  rw [toLp_apply_eq_sqrt_mul_toCochain f s, norm_mul,
    Complex.norm_of_nonneg (sqrt_weightOnUnoriented_pos S hk s).le, mul_pow,
    Real.sq_sqrt (S.weightOnUnoriented_pos hk s).le]
end CanonicalL2Properties

/-- Canonical embedding of a finitely supported cochain into `CanonicalL2Cochain S k hk`. -/
def canonicalL2OfCompact (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (f : UnorientedSimplex S.graph.toSimpleGraph k → ℂ)
    (hsupp : (Function.support f).Finite) : CanonicalL2Cochain S k hk :=
  ⟨⟨fun s ↦ (Real.sqrt (S.weightOnUnoriented s) : ℂ) * f s,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <|
      summable_of_ne_finset_zero (s := hsupp.toFinset) fun s hs ↦ by
        have hfs : f s = 0 := by by_contra hne; exact hs (hsupp.mem_toFinset.mpr hne)
        simp [hfs]⟩⟩

@[simp] theorem toCochain_canonicalL2OfCompact (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (f : UnorientedSimplex S.graph.toSimpleGraph k → ℂ) (hsupp : (Function.support f).Finite) :
    (canonicalL2OfCompact S hk f hsupp).toCochain = f := by
  ext s; exact mul_div_cancel_left₀ (f s)
    (Complex.ofReal_ne_zero.mpr (sqrt_weightOnUnoriented_pos S hk s).ne')

/-- Submodule of finitely supported cochains in `\ell^2_{\mathrm{can}}(m_k)`. -/
def compactCanonicalCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    Submodule ℂ (CanonicalL2Cochain S k hk) where
  carrier := { f | (Function.support f.toCochain).Finite }
  zero_mem' := by have h0 : (0 : CanonicalL2Cochain S k hk).toCochain = 0 := by ext; simp
                  simp [h0]
  add_mem' {f g} hf hg := (hf.union hg).subset fun s hs ↦ by
    simp only [Function.mem_support, CanonicalL2Cochain.toCochain_add] at hs
    by_contra h; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hs (by simp [h.1, h.2])
  smul_mem' _ {f} hf := hf.subset fun s hs ↦ by
    simp only [Function.mem_support, CanonicalL2Cochain.toCochain_smul] at hs
    exact right_ne_zero_of_mul hs

@[simp] theorem mem_compactCanonicalCore_iff {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}
    {f : CanonicalL2Cochain S k hk} :
    f ∈ compactCanonicalCore S k hk ↔ (Function.support f.toCochain).Finite := Iff.rfl

/-- Finitely supported canonical-basis cochains are dense in `\ell^2_{\mathrm{can}}(m_k)`. -/
theorem dense_compactCanonicalCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    Dense (compactCanonicalCore S k hk : Set (CanonicalL2Cochain S k hk)) := by
  classical
  rw [Metric.dense_iff]; intro f ε hε
  have hsum : HasSum (fun s : UnorientedSimplex S.graph.toSimpleGraph k ↦ ‖f.toLp s‖ ^ 2)
      (‖f.toLp‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f.toLp
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
  let g₀ : UnorientedSimplex S.graph.toSimpleGraph k → ℂ := fun s ↦
    if s ∈ F then f.toCochain s else 0
  have hg₀_fin : (Function.support g₀).Finite := F.finite_toSet.subset fun s hs ↦ by
    rw [Finset.mem_coe]; by_contra h; exact hs (by simp [g₀, h])
  let g := canonicalL2OfCompact S hk g₀ hg₀_fin
  refine ⟨g, ?_, by simpa [g] using hg₀_fin⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : ∀ s, ‖(g - f).toLp s‖ ^ 2 = if s ∈ F then 0 else ‖f.toLp s‖ ^ 2 := fun s ↦ by
    change ‖g.toLp s - f.toLp s‖ ^ 2 = _
    rw [toLp_apply_eq_sqrt_mul_toCochain g s, toLp_apply_eq_sqrt_mul_toCochain f s,
      toCochain_canonicalL2OfCompact]
    by_cases hs : s ∈ F
    · simp [g₀, hs]
    · simp only [g₀, hs, ↓reduceIte, mul_zero, zero_sub, norm_neg,
        ← toLp_apply_eq_sqrt_mul_toCochain f s]
  have hsum_diff : HasSum (fun s ↦ ‖(g - f).toLp s‖ ^ 2) (‖g - f‖ ^ 2) := by
    change HasSum (fun s ↦ ‖(g - f).toLp s‖ ^ 2) (‖(g - f).toLp‖ ^ 2)
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (g - f).toLp
  have hsum_F : HasSum (fun s ↦ if s ∈ F then ‖f.toLp s‖ ^ 2 else 0)
      (∑ s ∈ F, ‖f.toLp s‖ ^ 2) := by
    simpa using (hasSum_sum_of_ne_finset_zero
      (f := fun s ↦ if s ∈ F then ‖f.toLp s‖ ^ 2 else 0) (s := F) (fun s hs ↦ by simp [hs]) :
      HasSum (fun s ↦ if s ∈ F then ‖f.toLp s‖ ^ 2 else 0) _)
  have h_add : HasSum (fun s ↦ ‖f.toLp s‖ ^ 2) (‖g - f‖ ^ 2 + ∑ s ∈ F, ‖f.toLp s‖ ^ 2) := by
    convert hsum_diff.add hsum_F using 1; ext s; rw [hdiff s]; split_ifs <;> ring
  have hd := hF F le_rfl; rw [Real.dist_eq, abs_lt] at hd
  have hlt_sq : ‖g - f‖ ^ 2 < ε ^ 2 := by linarith [hsum.unique h_add]
  nlinarith [norm_nonneg (g - f)]

end CanonicalHilbertSpace

/-! ### 3. Canonical-basis operators and unitary equivalence (`thm:unitary-color`) -/

noncomputable section CanonicalOperatorsAndUnitary
variable {V : Type*} {n : ℕ}

/-- Canonical-basis coboundary `d^{k+1}_{\mathrm{sym},\mathrm{can}}` (`def:canonical-basis`). -/
def canonicalCoboundary (G : SimpleGraph V) {C : Type*} [LinearOrder C] (c : G.Coloring C)
    (k : ℕ) (f : UnorientedSimplex G k → ℂ) (s : UnorientedSimplex G (k + 1)) : ℂ :=
  ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * f ((canonRep c s).face i).toUnoriented

theorem canonicalCoboundary_def (G : SimpleGraph V) {C : Type*} [LinearOrder C]
    (c : G.Coloring C) (k : ℕ) (f : UnorientedSimplex G k → ℂ)
    (s : UnorientedSimplex G (k + 1)) :
    canonicalCoboundary G c k f s =
      ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * f ((canonRep c s).face i).toUnoriented := rfl

/-- Canonical-basis formal adjoint `\delta^{k+1}_{\mathrm{sym},\mathrm{can}}`. -/
def canonicalCodifferential (S : WeightedFlagComplex V n) {C : Type*} [LinearOrder C]
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (g : UnorientedSimplex S.graph.toSimpleGraph (k + 1) → ℂ)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) : ℂ :=
  ((S.weightOnUnoriented s)⁻¹ : ℂ) *
    ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph (canonRep c s) },
      (S.weightOnUnoriented ((canonRep c s).insertAt 0 z.1 z.2).toUnoriented : ℂ) *
        (((colorSign (c ∘ ((canonRep c s).insertAt 0 z.1 z.2).1) : ℤ) : ℂ) *
          g ((canonRep c s).insertAt 0 z.1 z.2).toUnoriented)

theorem canonicalCodifferential_def (S : WeightedFlagComplex V n) {C : Type*} [LinearOrder C]
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (g : UnorientedSimplex S.graph.toSimpleGraph (k + 1) → ℂ)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    canonicalCodifferential S c k g s = ((S.weightOnUnoriented s)⁻¹ : ℂ) *
      ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph (canonRep c s) },
        (S.weightOnUnoriented ((canonRep c s).insertAt 0 z.1 z.2).toUnoriented : ℂ) *
          (((colorSign (c ∘ ((canonRep c s).insertAt 0 z.1 z.2).1) : ℤ) : ℂ) *
            g ((canonRep c s).insertAt 0 z.1 z.2).toUnoriented) := rfl

/-- Skew down-Laplacian block `\mathbf{L}^-_{k,\mathrm{skew}}` (`\delta^0 = 0`). -/
def skewDownBlock (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) :
    OrderedClique S.graph.toSimpleGraph k → ℂ :=
  match k with | 0 => 0 | m + 1 => coboundary S.graph.toSimpleGraph m (codifferential S m f)

/-- Skew up-Laplacian block `\mathbf{L}^+_{k,\mathrm{skew}}` (`d^{n+1} = 0`). -/
def skewUpBlock (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) :
    OrderedClique S.graph.toSimpleGraph k → ℂ := by
  classical exact if k < n then codifferential S k (coboundary S.graph.toSimpleGraph k f) else 0

/-- Skew Hodge block `\Delta_{k,\mathrm{skew}} = \mathbf{L}^-_k + \mathbf{L}^+_k`. -/
def skewHodgeBlock (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) :
    OrderedClique S.graph.toSimpleGraph k → ℂ := skewDownBlock S k f + skewUpBlock S k f

/-- Canonical-basis down-Laplacian block `\mathbf{L}^{-,\mathrm{can}}_k`. -/
def canonicalDownBlock (S : WeightedFlagComplex V n) {C : Type*} [LinearOrder C]
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (f : UnorientedSimplex S.graph.toSimpleGraph k → ℂ) :
    UnorientedSimplex S.graph.toSimpleGraph k → ℂ :=
  match k with
  | 0 => 0
  | m + 1 => canonicalCoboundary S.graph.toSimpleGraph c m (canonicalCodifferential S c m f)

/-- Canonical-basis up-Laplacian block `\mathbf{L}^{+,\mathrm{can}}_k`. -/
def canonicalUpBlock (S : WeightedFlagComplex V n) {C : Type*} [LinearOrder C]
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (f : UnorientedSimplex S.graph.toSimpleGraph k → ℂ) :
    UnorientedSimplex S.graph.toSimpleGraph k → ℂ := by
  classical exact if k < n then
    canonicalCodifferential S c k (canonicalCoboundary S.graph.toSimpleGraph c k f) else 0

/-- Canonical-basis Hodge block `\Delta^{\mathrm{can}}_{k,\mathrm{sym}}`. -/
def canonicalHodgeBlock (S : WeightedFlagComplex V n) {C : Type*} [LinearOrder C]
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (f : UnorientedSimplex S.graph.toSimpleGraph k → ℂ) :
    UnorientedSimplex S.graph.toSimpleGraph k → ℂ :=
  canonicalDownBlock S c k f + canonicalUpBlock S c k f

section UnitaryEquivalence
variable {G : SimpleGraph V} {C : Type*} [LinearOrder C]

private lemma norm_unit_int_cast (z : ℤˣ) : ‖((z : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

private lemma unweightedColorUnitary_hasSum (c : G.Coloring C) {k : ℕ} (u : skewL2Subspace G k) :
    HasSum (fun s : UnorientedSimplex G k ↦ ‖unweightedToCochain u (canonRep c s)‖ ^ 2)
      (‖u‖ ^ 2) := by
  classical
  let v : lp (fun _ : OrderedClique G k ↦ ℂ) 2 := u.1
  have hv_sum : HasSum (fun x : OrderedClique G k ↦ ‖v x‖ ^ 2) (‖v‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  refine ((orderedCliqueEquivProd c k).symm.hasSum_iff.mpr hv_sum).prod_fiberwise fun s ↦ ?_
  change HasSum (fun π ↦ ‖v ((orderedCliqueEquivProd c k).symm (s, π))‖ ^ 2) _
  have hterm : ∀ π : Equiv.Perm (Fin (k + 1)),
      ‖v ((orderedCliqueEquivProd c k).symm (s, π))‖ ^ 2 = ‖v (canonRep c s)‖ ^ 2 := fun π ↦ by
    change ‖v ((canonRep c s).permute π)‖ ^ 2 = ‖v (canonRep c s)‖ ^ 2
    rw [show v ((canonRep c s).permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * v (canonRep c s)
      from u.2 (canonRep c s) π, norm_mul, norm_unit_int_cast, one_mul]
  have hval : ‖unweightedToCochain u (canonRep c s)‖ ^ 2 =
      ((k + 1).factorial : ℝ) * ‖v (canonRep c s)‖ ^ 2 := by
    change ‖v (canonRep c s) * (Real.sqrt ((k + 1).factorial) : ℂ)‖ ^ 2 = _
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hsum_c : (∑ _ : Equiv.Perm (Fin (k + 1)), ‖v (canonRep c s)‖ ^ 2) =
      ((k + 1).factorial : ℝ) * ‖v (canonRep c s)‖ ^ 2 := by
    simp [Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simpa only [hterm, hval] using hsum_c ▸ hasSum_fintype _

private lemma unweightedColorUnitary_inv_hasSum (c : G.Coloring C) {k : ℕ}
    (w : UnweightedCanonicalL2 G k) :
    HasSum (fun x : OrderedClique G k ↦
      ‖((colorSign (c ∘ x.1) : ℤ) : ℂ) * w x.toUnoriented /
        (Real.sqrt ((k + 1).factorial) : ℂ)‖ ^ 2) (‖w‖ ^ 2) := by
  classical
  have hw_sum : HasSum (fun s : UnorientedSimplex G k ↦ ‖w s‖ ^ 2) (‖w‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
  have hfac_pos : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard : Fintype.card (Equiv.Perm (Fin (k + 1))) •
      (((k + 1).factorial : ℝ)⁻¹ * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hfac_pos.ne', one_mul]
  have hprod : HasSum (fun p : UnorientedSimplex G k × Equiv.Perm (Fin (k + 1)) ↦
      ((k + 1).factorial : ℝ)⁻¹ * ‖w p.1‖ ^ 2) (‖w‖ ^ 2) :=
    hcard ▸ hasSum_fst_prod (β := Equiv.Perm (Fin (k + 1)))
      (hw_sum.mul_left ((k + 1).factorial : ℝ)⁻¹)
  have hpull : HasSum ((fun p : UnorientedSimplex G k × Equiv.Perm (Fin (k + 1)) ↦
      ((k + 1).factorial : ℝ)⁻¹ * ‖w p.1‖ ^ 2) ∘ orderedCliqueEquivProd c k) (‖w‖ ^ 2) :=
    (orderedCliqueEquivProd c k).hasSum_iff.mpr hprod
  have heq : ((fun p : UnorientedSimplex G k × Equiv.Perm (Fin (k + 1)) ↦
      ((k + 1).factorial : ℝ)⁻¹ * ‖w p.1‖ ^ 2) ∘ orderedCliqueEquivProd c k) =
      fun x ↦ ‖((colorSign (c ∘ x.1) : ℤ) : ℂ) * w x.toUnoriented /
        (Real.sqrt ((k + 1).factorial) : ℂ)‖ ^ 2 := funext fun x ↦ by
    change ((k + 1).factorial : ℝ)⁻¹ * ‖w x.toUnoriented‖ ^ 2 = _
    rw [norm_div, norm_mul, norm_unit_int_cast, one_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hfac_pos.le,
      div_eq_inv_mul]
  exact heq ▸ hpull

/-- Unweighted unitary equivalence `skewL2Subspace G k ≃ₗᵢ[ℂ] UnweightedCanonicalL2 G k`. -/
def unweightedColorUnitary (G : SimpleGraph V) (c : G.Coloring C) (k : ℕ) :
    skewL2Subspace G k ≃ₗᵢ[ℂ] UnweightedCanonicalL2 G k where
  toFun u := ⟨fun s ↦ unweightedToCochain u (canonRep c s),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (unweightedColorUnitary_hasSum c u).summable)⟩
  invFun w := ⟨⟨fun x ↦ ((colorSign (c ∘ x.1) : ℤ) : ℂ) * w x.toUnoriented /
      (Real.sqrt ((k + 1).factorial) : ℂ),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (unweightedColorUnitary_inv_hasSum c w).summable)⟩,
    fun x π ↦ by
      change ((colorSign (c ∘ (x.permute π).1) : ℤ) : ℂ) * w (x.permute π).toUnoriented /
          (Real.sqrt ((k + 1).factorial) : ℂ) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (((colorSign (c ∘ x.1) : ℤ) : ℂ) * w x.toUnoriented /
          (Real.sqrt ((k + 1).factorial) : ℂ))
      rw [x.toUnoriented_permute, show c ∘ (x.permute π).1 = (c ∘ x.1) ∘ π from rfl,
        colorSign_comp_perm (coloring_injective_on_clique c x.2) π, Units.val_mul, Int.cast_mul]
      ring⟩
  left_inv u := by
    ext x
    have hfac : (Real.sqrt ((k + 1).factorial) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have hsq : ((colorSign (c ∘ x.1) : ℤ) : ℂ) * ((colorSign (c ∘ x.1) : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (colorSign (c ∘ x.1)) with h | h <;> simp [h]
    change ((colorSign (c ∘ x.1) : ℤ) : ℂ) * unweightedToCochain u (canonRep c x.toUnoriented) /
        (Real.sqrt ((k + 1).factorial) : ℂ) = u.1 x
    rw [isSkewCochain_apply_canonRep c (isSkewCochain_unweightedToCochain u) x,
      unweightedToCochain_def, ← mul_assoc, hsq, one_mul, mul_div_cancel_right₀ _ hfac]
  right_inv w := by
    ext s
    have hfac : (Real.sqrt ((k + 1).factorial) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    change (((colorSign (c ∘ (canonRep c s).1) : ℤ) : ℂ) * w (canonRep c s).toUnoriented /
      (Real.sqrt ((k + 1).factorial) : ℂ)) * (Real.sqrt ((k + 1).factorial) : ℂ) = w s
    rw [div_mul_cancel₀ _ hfac, canonRep_toUnoriented,
      colorSign_of_strictMono (strictMono_comp_canonRep c s)]; simp
  map_add' u₁ u₂ := by
    ext s; change unweightedToCochain (u₁ + u₂) (canonRep c s) = _
    simp only [unweightedToCochain_def, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' a u := by
    ext s; change unweightedToCochain (a • u) (canonRep c s) = _
    simp only [unweightedToCochain_def, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring
  norm_map' u := by
    let out : UnweightedCanonicalL2 G k := ⟨fun s ↦ unweightedToCochain u (canonRep c s),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (unweightedColorUnitary_hasSum c u).summable)⟩
    change ‖out‖ = ‖u‖
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) out
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
    have hsq : ‖out‖ ^ 2 = ‖u‖ ^ 2 := hlp.trans (unweightedColorUnitary_hasSum c u).tsum_eq
    nlinarith [norm_nonneg out, norm_nonneg u]

@[simp] theorem unweightedColorUnitary_apply (G : SimpleGraph V) (c : G.Coloring C) (k : ℕ)
    (u : skewL2Subspace G k) (s : UnorientedSimplex G k) :
    unweightedColorUnitary G c k u s = unweightedToCochain u (canonRep c s) := rfl

@[simp] theorem unweightedColorUnitary_symm_apply (G : SimpleGraph V) (c : G.Coloring C)
    (k : ℕ) (w : UnweightedCanonicalL2 G k) (x : OrderedClique G k) :
    ((unweightedColorUnitary G c k).symm w).1 x = ((colorSign (c ∘ x.1) : ℤ) : ℂ) *
      w x.toUnoriented / (Real.sqrt ((k + 1).factorial) : ℂ) := rfl

end UnitaryEquivalence

section WeightedUnitaryAndIntertwining
variable {C : Type*} [LinearOrder C]

/-- Unitary equivalence `U_k : \ell^2_{\mathrm{skew}}(m_k) \simeq \ell^2_{\mathrm{can}}(m_k)`
(`thm:unitary-color`). -/
def colorUnitary (S : WeightedFlagComplex V n) (c : S.graph.toSimpleGraph.Coloring C)
    (k : ℕ) (hk : k ≤ n) : WeightedL2Cochain S k hk ≃ₗᵢ[ℂ] CanonicalL2Cochain S k hk :=
  ((unweightedToWeightedEquiv S k hk).symm.trans
    (unweightedColorUnitary S.graph.toSimpleGraph c k)).trans (unweightedToCanonicalEquiv S k hk)

@[simp] theorem colorUnitary_toCochain (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (f : WeightedL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (colorUnitary S c k hk f).toCochain s = f.toCochain (canonRep c s) := by
  rw [colorUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    unweightedToCanonicalEquiv_toCochain, unweightedColorUnitary_apply,
    unweightedToWeightedEquiv_symm_apply, WeightedL2Cochain.toCochain_def,
    unweightedToCochain_def]
  have hw : S.weightOnClique (canonRep c s) = S.weightOnUnoriented s := by
    simpa [canonRep_toUnoriented] using
      (S.weightOnUnoriented_toUnoriented_eq (canonRep c s)).symm
  rw [hw, Real.sqrt_div (S.weightOnUnoriented_pos hk s).le, Complex.ofReal_div,
    div_div_eq_mul_div, mul_comm (f.toSkewLp.1 (canonRep c s))]

@[simp] theorem colorUnitary_symm_toCochain (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (g : CanonicalL2Cochain S k hk)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    ((colorUnitary S c k hk).symm g).toCochain x =
      ((colorSign (c ∘ x.1) : ℤ) : ℂ) * g.toCochain x.toUnoriented := by
  have hc := colorUnitary_toCochain S c k hk ((colorUnitary S c k hk).symm g) x.toUnoriented
  rw [LinearIsometryEquiv.apply_symm_apply] at hc
  rw [isSkewCochain_apply_eq_colorSign_mul_canonRep c
    (isSkewCochain_toCochain ((colorUnitary S c k hk).symm g)) x, hc]

private lemma finite_support_of_canonRep {G : SimpleGraph V} (c : G.Coloring C) {k : ℕ}
    {f : OrderedClique G k → ℂ} (hf : IsSkewCochain G k f)
    (hsupp : (Function.support fun s ↦ f (canonRep c s)).Finite) :
    (Function.support f).Finite := by
  classical
  refine (hsupp.toFinset.biUnion fun s ↦ Finset.univ.image
    fun π : Equiv.Perm (Fin (k + 1)) ↦ (canonRep c s).permute π).finite_toSet.subset
    fun x hx ↦ ?_
  have hne : f (canonRep c x.toUnoriented) ≠ 0 := fun hz ↦ hx <| by
    rw [isSkewCochain_apply_eq_colorSign_mul_canonRep c hf x, hz, mul_zero]
  obtain ⟨π, hπ⟩ := OrderedClique.toUnoriented_eq_iff_exists_perm.mp
    (canonRep_toUnoriented c x.toUnoriented).symm
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x.toUnoriented,
    hsupp.mem_toFinset.mpr hne, Finset.mem_image.mpr ⟨π, Finset.mem_univ _, hπ.symm⟩⟩)

theorem mem_compactCanonicalCore_colorUnitary_iff (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} {hk : k ≤ n}
    (f : WeightedL2Cochain S k hk) :
    colorUnitary S c k hk f ∈ compactCanonicalCore S k hk ↔ f ∈ compactSkewCore S k hk := by
  simp only [mem_compactCanonicalCore_iff, mem_compactSkewCore_iff]
  refine ⟨fun hsupp ↦ finite_support_of_canonRep c (isSkewCochain_toCochain f)
      (by simpa [Function.support, colorUnitary_toCochain] using hsupp),
    fun hsupp ↦ (hsupp.preimage (canonRep_injective c k).injOn).subset fun s hs ↦ ?_⟩
  simpa [Function.mem_support, colorUnitary_toCochain] using hs

theorem mem_compactSkewCore_colorUnitary_symm_iff (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} {hk : k ≤ n}
    (g : CanonicalL2Cochain S k hk) :
    (colorUnitary S c k hk).symm g ∈ compactSkewCore S k hk ↔
      g ∈ compactCanonicalCore S k hk := by
  simpa using
    (mem_compactCanonicalCore_colorUnitary_iff S c ((colorUnitary S c k hk).symm g)).symm

/-- Linear bijection between compactly supported skew and canonical cores. -/
def compactCoreColorEquiv (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) :
    compactSkewCore S k hk ≃ₗ[ℂ] compactCanonicalCore S k hk where
  toFun f :=
    ⟨colorUnitary S c k hk f.1, (mem_compactCanonicalCore_colorUnitary_iff S c f.1).mpr f.2⟩
  invFun g :=
    ⟨(colorUnitary S c k hk).symm g.1,
      (mem_compactSkewCore_colorUnitary_symm_iff S c g.1).mpr g.2⟩
  left_inv f := Subtype.ext ((colorUnitary S c k hk).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((colorUnitary S c k hk).apply_symm_apply g.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem colorUnitary_comp_unweightedToWeightedEquiv (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n)
    (u : skewL2Subspace S.graph.toSimpleGraph k) :
    colorUnitary S c k hk (unweightedToWeightedEquiv S k hk u) =
      unweightedToCanonicalEquiv S k hk
        (unweightedColorUnitary S.graph.toSimpleGraph c k u) := rfl

/-- Diagonal weight multiplication `M_k^{\mathrm{skew}}` on `compactSkewCore`. -/
def diagMulSkewCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (f : compactSkewCore S k hk) : compactSkewCore S k hk :=
  ⟨weightedL2OfCompact S hk (fun x ↦ (S.weightOnClique x : ℂ) * f.1.toCochain x)
      (fun x π ↦ by simp only [S.weightOnClique_permute, isSkewCochain_toCochain f.1 x π]; ring)
      (f.2.subset fun _ hx ↦ right_ne_zero_of_mul hx),
    weightedL2OfCompact_mem_compactSkewCore S hk _ _ _⟩

@[simp] theorem diagMulSkewCore_toCochain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (f : compactSkewCore S k hk) (x : OrderedClique S.graph.toSimpleGraph k) :
    (diagMulSkewCore S k hk f).1.toCochain x = (S.weightOnClique x : ℂ) * f.1.toCochain x :=
  congr_fun (toCochain_weightedL2OfCompact S hk
    (fun y ↦ (S.weightOnClique y : ℂ) * f.1.toCochain y)
    (fun y π ↦ by simp only [S.weightOnClique_permute, isSkewCochain_toCochain f.1 y π]; ring)
    (f.2.subset fun _ hy ↦ right_ne_zero_of_mul hy)) x

/-- Diagonal weight multiplication `M_k^{\mathrm{can}}` on `compactCanonicalCore`. -/
def diagMulCanCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (g : compactCanonicalCore S k hk) : compactCanonicalCore S k hk :=
  ⟨canonicalL2OfCompact S hk (fun s ↦ (S.weightOnUnoriented s : ℂ) * g.1.toCochain s)
      (g.2.subset fun _ hs ↦ right_ne_zero_of_mul hs),
    by rw [mem_compactCanonicalCore_iff, toCochain_canonicalL2OfCompact]
       exact g.2.subset fun _ hs ↦ right_ne_zero_of_mul hs⟩

@[simp] theorem diagMulCanCore_toCochain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (g : compactCanonicalCore S k hk) (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (diagMulCanCore S k hk g).1.toCochain s = (S.weightOnUnoriented s : ℂ) * g.1.toCochain s := by
  simp [diagMulCanCore]

/-- Intertwining `U_k M_k^{\mathrm{skew}} = M_k^{\mathrm{can}} U_k` (`thm:unitary-color`). -/
theorem compactCoreColorEquiv_diagMul (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (f : compactSkewCore S k hk) :
    compactCoreColorEquiv S c k hk (diagMulSkewCore S k hk f) =
      diagMulCanCore S k hk (compactCoreColorEquiv S c k hk f) := by
  apply Subtype.ext; apply CanonicalL2Cochain.ext; apply lp.ext; ext s
  rw [toLp_apply_eq_sqrt_mul_toCochain, toLp_apply_eq_sqrt_mul_toCochain]; congr 1
  change (colorUnitary S c k hk (diagMulSkewCore S k hk f).1).toCochain s =
    (diagMulCanCore S k hk (compactCoreColorEquiv S c k hk f)).1.toCochain s
  simp only [colorUnitary_toCochain, diagMulSkewCore_toCochain, diagMulCanCore_toCochain]
  change (S.weightOnClique (canonRep c s) : ℂ) * f.1.toCochain (canonRep c s) =
    (S.weightOnUnoriented s : ℂ) * (colorUnitary S c k hk f.1).toCochain s
  simpa [canonRep_toUnoriented] using
    congrArg (fun r : ℝ ↦ (r : ℂ) * f.1.toCochain (canonRep c s))
      (S.weightOnUnoriented_toUnoriented_eq (canonRep c s)).symm

/-- Lift of a canonical-basis function to a skew cochain agreeing with it on `canonRep c`. -/
def skewOfCanonical {G : SimpleGraph V} (c : G.Coloring C) (k : ℕ)
    (f : UnorientedSimplex G k → ℂ) (x : OrderedClique G k) : ℂ :=
  ((colorSign (c ∘ x.1) : ℤ) : ℂ) * f x.toUnoriented

theorem isSkewCochain_skewOfCanonical {G : SimpleGraph V} (c : G.Coloring C) (k : ℕ)
    (f : UnorientedSimplex G k → ℂ) : IsSkewCochain G k (skewOfCanonical c k f) := fun x π ↦ by
  simp only [skewOfCanonical, OrderedClique.toUnoriented_permute,
    show c ∘ (x.permute π).1 = (c ∘ x.1) ∘ π from rfl,
    colorSign_comp_perm (coloring_injective_on_clique c x.2) π, Units.val_mul, Int.cast_mul]; ring

@[simp] theorem skewOfCanonical_canonRep {G : SimpleGraph V} (c : G.Coloring C) (k : ℕ)
    (f : UnorientedSimplex G k → ℂ) (s : UnorientedSimplex G k) :
    skewOfCanonical c k f (canonRep c s) = f s := by
  simp [skewOfCanonical, colorSign_of_strictMono (strictMono_comp_canonRep c s)]

theorem finite_support_skewOfCanonical {G : SimpleGraph V} (c : G.Coloring C) (k : ℕ)
    {f : UnorientedSimplex G k → ℂ} (hsupp : (Function.support f).Finite) :
    (Function.support (skewOfCanonical c k f)).Finite :=
  finite_support_of_canonRep c (isSkewCochain_skewOfCanonical c k f) (by simpa using hsupp)

/-- Coboundary intertwining `eq:U-intertwines-d` on cochains. -/
theorem coboundary_canonRep {G : SimpleGraph V} (c : G.Coloring C) (k : ℕ)
    (f : OrderedClique G k → ℂ) (s : UnorientedSimplex G (k + 1)) :
    coboundary G k f (canonRep c s) = canonicalCoboundary G c k (fun t ↦ f (canonRep c t)) s := by
  rw [coboundary_def, canonicalCoboundary_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_lhs => rw [face_canonRep_eq c s i]

theorem colorUnitary_coboundary (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n) (f : WeightedL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph (k + 1)) :
    coboundary S.graph.toSimpleGraph k f.toCochain (canonRep c s) =
      canonicalCoboundary S.graph.toSimpleGraph c k (colorUnitary S c k hk f).toCochain s := by
  rw [coboundary_canonRep c k f.toCochain s]
  congr 1; ext t; exact (colorUnitary_toCochain S c k hk f t).symm

/-- **Theorem 5.5(1)** (`thm:unitary-color`): `d^{k+1}_{\mathrm{sym},\mathrm{can}} \circ
d^k_{\mathrm{sym},\mathrm{can}} = 0`. -/
@[simp] theorem canonicalCoboundary_comp_canonicalCoboundary {G : SimpleGraph V}
    (c : G.Coloring C) (k : ℕ) (f : UnorientedSimplex G k → ℂ) :
    canonicalCoboundary G c (k + 1) (canonicalCoboundary G c k f) = 0 := by
  ext s
  have h1 : canonicalCoboundary G c k f =
      fun t ↦ coboundary G k (skewOfCanonical c k f) (canonRep c t) := by
    ext t; rw [coboundary_canonRep c k]; simp
  rw [h1, ← coboundary_canonRep c (k + 1), coboundary_comp_coboundary]; rfl

/-- Codifferential intertwining on skew cochains (`thm:unitary-color`). -/
theorem codifferential_canonRep (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    {g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ}
    (hg : IsSkewCochain S.graph.toSimpleGraph (k + 1) g)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    codifferential S k g (canonRep c s) =
      canonicalCodifferential S c k (fun t ↦ g (canonRep c t)) s := by
  rw [codifferential_def, canonicalCodifferential_def]
  have hw0 : S.weightOnClique (canonRep c s) = S.weightOnUnoriented s := by
    simpa [canonRep_toUnoriented] using
      (S.weightOnUnoriented_toUnoriented_eq (canonRep c s)).symm
  rw [hw0]; congr 1; refine tsum_congr fun z ↦ ?_
  have hwz : S.weightOnClique ((canonRep c s).insertAt 0 z.1 z.2) =
      S.weightOnUnoriented ((canonRep c s).insertAt 0 z.1 z.2).toUnoriented :=
    (S.weightOnUnoriented_toUnoriented_eq ((canonRep c s).insertAt 0 z.1 z.2)).symm
  rw [hwz, isSkewCochain_apply_eq_colorSign_mul_canonRep c hg _]

theorem colorUnitary_codifferential (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk₁ : k + 1 ≤ n)
    (g : WeightedL2Cochain S (k + 1) hk₁) (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    codifferential S k g.toCochain (canonRep c s) =
      canonicalCodifferential S c k (colorUnitary S c (k + 1) hk₁ g).toCochain s := by
  have hfn : (fun t ↦ g.toCochain (canonRep c t)) =
      (colorUnitary S c (k + 1) hk₁ g).toCochain := by ext t; simp
  rw [← hfn]; exact codifferential_canonRep S c k (isSkewCochain_toCochain g) s

/-- `canonicalCodifferential` preserves finite support without local finiteness. -/
theorem finite_support_canonicalCodifferential (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ}
    {g : UnorientedSimplex S.graph.toSimpleGraph (k + 1) → ℂ}
    (hgsupp : (Function.support g).Finite) :
    (Function.support (canonicalCodifferential S c k g)).Finite := by
  have hskew := finite_support_codifferential (S := S) (k := k)
    (finite_support_skewOfCanonical c (k + 1) hgsupp)
  refine (hskew.preimage (canonRep_injective c k).injOn).subset fun s hs ↦ ?_
  have heq : canonicalCodifferential S c k g s =
      codifferential S k (skewOfCanonical c (k + 1) g) (canonRep c s) := by
    rw [codifferential_canonRep S c k (isSkewCochain_skewOfCanonical c (k + 1) g) s]; simp
  simpa [Function.mem_support, ← heq] using hs

theorem tsum_skew_inner_eq_unoriented (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {m : ℕ}
    {f g : OrderedClique S.graph.toSimpleGraph m → ℂ}
    (hf : IsSkewCochain S.graph.toSimpleGraph m f)
    (hg : IsSkewCochain S.graph.toSimpleGraph m g)
    {u v : UnorientedSimplex S.graph.toSimpleGraph m → ℂ}
    (hu : ∀ s, f (canonRep c s) = u s) (hv : ∀ s, g (canonRep c s) = v s) :
    (((m + 1).factorial : ℝ)⁻¹ : ℂ) * ∑' x, (S.weightOnClique x : ℂ) * star (f x) * g x =
      ∑' s, (S.weightOnUnoriented s : ℂ) * star (u s) * v s := by
  have hsmul := tsum_orderedClique_eq_inv_smul_unoriented c (k := m)
    (ψ := fun x ↦ (S.weightOnClique x : ℂ) * star (f x) * g x)
    (φ := fun s ↦ (S.weightOnUnoriented s : ℂ) * star (u s) * v s) fun s π ↦ by
      rw [S.weightOnClique_permute, hf (canonRep c s) π, hg (canonRep c s) π,
        ← S.weightOnUnoriented_toUnoriented_eq (canonRep c s), canonRep_toUnoriented, hu s, hv s]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> simp [hπ]
  simpa [Complex.real_smul] using hsmul

theorem tsum_skew_norm_sq_eq_unoriented (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {m : ℕ}
    {f : OrderedClique S.graph.toSimpleGraph m → ℂ}
    (hf : IsSkewCochain S.graph.toSimpleGraph m f)
    {u : UnorientedSimplex S.graph.toSimpleGraph m → ℂ} (hu : ∀ s, f (canonRep c s) = u s) :
    ((m + 1).factorial : ℝ)⁻¹ * ∑' x, S.weightOnClique x * ‖f x‖ ^ 2 =
      ∑' s, S.weightOnUnoriented s * ‖u s‖ ^ 2 := by
  have hsmul := tsum_orderedClique_eq_inv_smul_unoriented c (k := m)
    (ψ := fun x ↦ S.weightOnClique x * ‖f x‖ ^ 2)
    (φ := fun s ↦ S.weightOnUnoriented s * ‖u s‖ ^ 2) fun s π ↦ by
      rw [S.weightOnClique_permute, hf (canonRep c s) π, norm_mul, norm_unit_int_cast, one_mul,
        ← S.weightOnUnoriented_toUnoriented_eq (canonRep c s), canonRep_toUnoriented, hu s]
  simpa [smul_eq_mul] using hsmul

/-- Canonical Green's identity on finitely supported `v` (`def:canonical-basis`). -/
theorem tsum_inner_canonicalCoboundary_eq_canonicalCodifferential (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n)
    (u : UnorientedSimplex S.graph.toSimpleGraph k → ℂ)
    {v : UnorientedSimplex S.graph.toSimpleGraph (k + 1) → ℂ}
    (hvsupp : (Function.support v).Finite) :
    ∑' s, (S.weightOnUnoriented s : ℂ) *
        star (canonicalCoboundary S.graph.toSimpleGraph c k u s) * v s =
      ∑' t, (S.weightOnUnoriented t : ℂ) * star (u t) * canonicalCodifferential S c k v t := by
  have hfu := isSkewCochain_skewOfCanonical c k u
  have hgv := isSkewCochain_skewOfCanonical c (k + 1) v
  rw [← tsum_skew_inner_eq_unoriented S c (isSkewCochain_coboundary hfu) hgv
      (fun s ↦ by rw [coboundary_canonRep c k]; simp) (skewOfCanonical_canonRep c (k + 1) v),
    ← tsum_skew_inner_eq_unoriented S c hfu (isSkewCochain_codifferential hgv)
      (skewOfCanonical_canonRep c k u)
      (fun t ↦ by rw [codifferential_canonRep S c k hgv t]; simp)]
  exact tsum_inner_coboundary_eq_codifferential hk _ hgv
    (finite_support_skewOfCanonical c (k + 1) hvsupp)

/-- Nilpotency `\delta^k_{\mathrm{sym},\mathrm{can}} \circ
\delta^{k+1}_{\mathrm{sym},\mathrm{can}} = 0` on finite support. -/
theorem canonicalCodifferential_comp_canonicalCodifferential (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k + 1 ≤ n)
    {g : UnorientedSimplex S.graph.toSimpleGraph (k + 2) → ℂ}
    (hgsupp : (Function.support g).Finite) :
    canonicalCodifferential S c k (canonicalCodifferential S c (k + 1) g) = 0 := by
  ext s
  have h1 : canonicalCodifferential S c (k + 1) g =
      fun t ↦ codifferential S (k + 1) (skewOfCanonical c (k + 2) g) (canonRep c t) := by
    ext t; rw [codifferential_canonRep S c (k + 1) (isSkewCochain_skewOfCanonical c (k + 2) g)]
    simp
  rw [h1, ← codifferential_canonRep S c k
    (isSkewCochain_codifferential (isSkewCochain_skewOfCanonical c (k + 2) g)) s,
    codifferential_comp_codifferential hk (isSkewCochain_skewOfCanonical c (k + 2) g)
      (finite_support_skewOfCanonical c (k + 2) hgsupp)]; rfl

theorem skewDownBlock_canonRep (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    {f : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hf : IsSkewCochain S.graph.toSimpleGraph k f)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    skewDownBlock S k f (canonRep c s) =
      canonicalDownBlock S c k (fun t ↦ f (canonRep c t)) s := by
  cases k with
  | zero => rfl
  | succ m =>
    change coboundary _ m (codifferential S m f) (canonRep c s) =
      canonicalCoboundary _ c m (canonicalCodifferential S c m _) s
    rw [coboundary_canonRep c m _ s]; congr 1; ext t; exact codifferential_canonRep S c m hf t

theorem skewUpBlock_canonRep (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    {f : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hf : IsSkewCochain S.graph.toSimpleGraph k f)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    skewUpBlock S k f (canonRep c s) =
      canonicalUpBlock S c k (fun t ↦ f (canonRep c t)) s := by
  classical
  by_cases hk : k < n
  · simp only [skewUpBlock, canonicalUpBlock, hk, ↓reduceIte]
    rw [codifferential_canonRep S c k (isSkewCochain_coboundary hf) s]
    congr 1; ext t; exact coboundary_canonRep c k f t
  · simp [skewUpBlock, canonicalUpBlock, hk]

theorem skewHodgeBlock_canonRep (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    {f : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hf : IsSkewCochain S.graph.toSimpleGraph k f)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    skewHodgeBlock S k f (canonRep c s) =
      canonicalHodgeBlock S c k (fun t ↦ f (canonRep c t)) s :=
  congrArg₂ (· + ·) (skewDownBlock_canonRep S c k hf s) (skewUpBlock_canonRep S c k hf s)

/-- **Theorem 5.5(2)** (`eq:UDeltaU`): `U_k \Delta_{k,\mathrm{skew}} =
\Delta^{\mathrm{can}}_{k,\mathrm{sym}} U_k` on cochains. -/
theorem colorUnitary_skewHodgeBlock (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n) (f : WeightedL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    skewHodgeBlock S k f.toCochain (canonRep c s) =
      canonicalHodgeBlock S c k (colorUnitary S c k hk f).toCochain s := by
  have hfn : (fun t ↦ f.toCochain (canonRep c t)) = (colorUnitary S c k hk f).toCochain := by
    ext t; simp
  rw [← hfn]; exact skewHodgeBlock_canonRep S c k (isSkewCochain_toCochain f) s

theorem colorUnitary_skewHodgeBlock_symm (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n) (g : CanonicalL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    skewHodgeBlock S k ((colorUnitary S c k hk).symm g).toCochain (canonRep c s) =
      canonicalHodgeBlock S c k g.toCochain s := by
  simpa using colorUnitary_skewHodgeBlock S c hk ((colorUnitary S c k hk).symm g) s

/-! #### Quadratic-form and normalized-block transfer helpers -/

theorem tsum_canonicalCoboundary_inner_eq_tsum_coboundary (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n)
    (u v : CanonicalL2Cochain S k hk) :
    ∑' s, (S.weightOnUnoriented s : ℂ) *
        star (canonicalCoboundary S.graph.toSimpleGraph c k u.toCochain s) *
        canonicalCoboundary S.graph.toSimpleGraph c k v.toCochain s =
      (((k + 2).factorial : ℝ)⁻¹ : ℂ) * ∑' x, (S.weightOnClique x : ℂ) *
        star (coboundary S.graph.toSimpleGraph k ((colorUnitary S c k hk).symm u).toCochain x) *
        coboundary S.graph.toSimpleGraph k ((colorUnitary S c k hk).symm v).toCochain x :=
  (tsum_skew_inner_eq_unoriented S c
    (isSkewCochain_coboundary (isSkewCochain_toCochain ((colorUnitary S c k hk).symm u)))
    (isSkewCochain_coboundary (isSkewCochain_toCochain ((colorUnitary S c k hk).symm v)))
    (fun s ↦ (colorUnitary_coboundary S c hk ((colorUnitary S c k hk).symm u) s).trans (by simp))
    (fun s ↦ (colorUnitary_coboundary S c hk ((colorUnitary S c k hk).symm v) s).trans (by simp))
    ).symm

theorem tsum_canonicalCoboundary_norm_sq_eq (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n) (u : CanonicalL2Cochain S k hk) :
    ∑' s, S.weightOnUnoriented s *
        ‖canonicalCoboundary S.graph.toSimpleGraph c k u.toCochain s‖ ^ 2 =
      ((k + 2).factorial : ℝ)⁻¹ * ∑' x, S.weightOnClique x *
        ‖coboundary S.graph.toSimpleGraph k ((colorUnitary S c k hk).symm u).toCochain x‖ ^ 2 :=
  (tsum_skew_norm_sq_eq_unoriented S c
    (isSkewCochain_coboundary (isSkewCochain_toCochain ((colorUnitary S c k hk).symm u)))
    (fun s ↦ (colorUnitary_coboundary S c hk ((colorUnitary S c k hk).symm u) s).trans (by simp))
    ).symm

theorem tsum_canonicalCodifferential_inner_eq_tsum_codifferential (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk₁ : k + 1 ≤ n)
    (u v : CanonicalL2Cochain S (k + 1) hk₁) :
    ∑' s, (S.weightOnUnoriented s : ℂ) * star (canonicalCodifferential S c k u.toCochain s) *
        canonicalCodifferential S c k v.toCochain s =
      (((k + 1).factorial : ℝ)⁻¹ : ℂ) * ∑' x, (S.weightOnClique x : ℂ) *
        star (codifferential S k ((colorUnitary S c (k + 1) hk₁).symm u).toCochain x) *
        codifferential S k ((colorUnitary S c (k + 1) hk₁).symm v).toCochain x :=
  (tsum_skew_inner_eq_unoriented S c
    (isSkewCochain_codifferential
      (isSkewCochain_toCochain ((colorUnitary S c (k + 1) hk₁).symm u)))
    (isSkewCochain_codifferential
      (isSkewCochain_toCochain ((colorUnitary S c (k + 1) hk₁).symm v)))
    (fun s ↦
      (colorUnitary_codifferential S c hk₁ ((colorUnitary S c (k + 1) hk₁).symm u) s).trans
        (by simp))
    (fun s ↦
      (colorUnitary_codifferential S c hk₁ ((colorUnitary S c (k + 1) hk₁).symm v) s).trans
        (by simp))).symm

theorem tsum_canonicalCodifferential_norm_sq_eq (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk₁ : k + 1 ≤ n)
    (u : CanonicalL2Cochain S (k + 1) hk₁) :
    ∑' s, S.weightOnUnoriented s * ‖canonicalCodifferential S c k u.toCochain s‖ ^ 2 =
      ((k + 1).factorial : ℝ)⁻¹ * ∑' x, S.weightOnClique x *
        ‖codifferential S k ((colorUnitary S c (k + 1) hk₁).symm u).toCochain x‖ ^ 2 :=
  (tsum_skew_norm_sq_eq_unoriented S c
    (isSkewCochain_codifferential
      (isSkewCochain_toCochain ((colorUnitary S c (k + 1) hk₁).symm u)))
    (fun s ↦
      (colorUnitary_codifferential S c hk₁ ((colorUnitary S c (k + 1) hk₁).symm u) s).trans
        (by simp))).symm

theorem canonicalL2_eq_colorUnitary_iff (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {m : ℕ} (hm : m ≤ n)
    (g : CanonicalL2Cochain S m hm) (f : WeightedL2Cochain S m hm) :
    g = colorUnitary S c m hm f ↔ ∀ s, g.toCochain s = f.toCochain (canonRep c s) := by
  refine ⟨fun h s ↦ by rw [h, colorUnitary_toCochain], fun h ↦ ?_⟩
  apply CanonicalL2Cochain.ext; apply lp.ext; ext s
  rw [toLp_apply_eq_sqrt_mul_toCochain, toLp_apply_eq_sqrt_mul_toCochain, h s,
    colorUnitary_toCochain]

theorem canonicalL2_eq_colorUnitary_of_coboundary (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n) (hk₁ : k + 1 ≤ n)
    (u : CanonicalL2Cochain S k hk)
    {d_can : CanonicalL2Cochain S (k + 1) hk₁} {d_skew : WeightedL2Cochain S (k + 1) hk₁}
    (hcan : d_can.toCochain = canonicalCoboundary S.graph.toSimpleGraph c k u.toCochain)
    (hskew : d_skew.toCochain =
      coboundary S.graph.toSimpleGraph k ((colorUnitary S c k hk).symm u).toCochain) :
    d_can = colorUnitary S c (k + 1) hk₁ d_skew :=
  (canonicalL2_eq_colorUnitary_iff S c hk₁ d_can d_skew).mpr fun s ↦ by
    rw [hcan, hskew]
    simpa using (colorUnitary_coboundary S c hk ((colorUnitary S c k hk).symm u) s).symm

/-- Normalized skew Hodge block `\widetilde{\Delta}_{k,\mathrm{skew}}`. -/
def normalizedSkewHodgeBlock (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) : ℂ :=
  (Real.sqrt (S.weightOnClique x) : ℂ) *
    skewHodgeBlock S k (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) x

/-- Normalized canonical Hodge block `\widetilde{\Delta}^{\mathrm{can}}_{k,\mathrm{sym}}`. -/
def normalizedCanonicalHodgeBlock (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (ψ : UnorientedSimplex S.graph.toSimpleGraph k → ℂ)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) : ℂ :=
  (Real.sqrt (S.weightOnUnoriented s) : ℂ) *
    canonicalHodgeBlock S c k (fun t ↦ ψ t / (Real.sqrt (S.weightOnUnoriented t) : ℂ)) s

/-- Intertwining `U_k \widetilde{\Delta}_{k,\mathrm{skew}} =
\widetilde{\Delta}^{\mathrm{can}}_{k,\mathrm{sym}} U_k` for the normalized blocks. -/
theorem unweightedColorUnitary_normalizedSkewHodgeBlock (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (u : skewL2Subspace S.graph.toSimpleGraph k)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    normalizedSkewHodgeBlock S k (unweightedToCochain u) (canonRep c s) =
      normalizedCanonicalHodgeBlock S c k
        (unweightedColorUnitary S.graph.toSimpleGraph c k u) s := by
  have hskew : IsSkewCochain S.graph.toSimpleGraph k
      (fun y ↦ unweightedToCochain u y / (Real.sqrt (S.weightOnClique y) : ℂ)) := fun y π ↦ by
    dsimp only
    rw [S.weightOnClique_permute, isSkewCochain_unweightedToCochain u y π, mul_div_assoc]
  have hw0 : S.weightOnClique (canonRep c s) = S.weightOnUnoriented s := by
    simpa [canonRep_toUnoriented] using (S.weightOnUnoriented_toUnoriented_eq (canonRep c s)).symm
  have harg : (fun t ↦ unweightedToCochain u (canonRep c t) /
      (Real.sqrt (S.weightOnClique (canonRep c t)) : ℂ)) =
      fun t ↦ unweightedColorUnitary S.graph.toSimpleGraph c k u t /
        (Real.sqrt (S.weightOnUnoriented t) : ℂ) := by
    ext t
    have hwt : S.weightOnClique (canonRep c t) = S.weightOnUnoriented t := by
      simpa [canonRep_toUnoriented] using
        (S.weightOnUnoriented_toUnoriented_eq (canonRep c t)).symm
    rw [unweightedColorUnitary_apply, hwt]
  rw [normalizedSkewHodgeBlock, normalizedCanonicalHodgeBlock, hw0,
    skewHodgeBlock_canonRep S c k hskew s, harg]

end WeightedUnitaryAndIntertwining
end CanonicalOperatorsAndUnitary

/-! ### 4. Reference-basis signs and obstruction (`rem:unitary-correction`) -/

section RemarkUnitaryCorrection
variable {V C : Type*} {n : ℕ} [LinearOrder C]

/-- Pointwise sign-multiplication formula relative to a reference orientation `refRep`
(`rem:unitary-correction`). -/
theorem colorUnitary_toCochain_eq_colorSign_mul_ref (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) {k : ℕ} (hk : k ≤ n)
    (refRep : UnorientedSimplex S.graph.toSimpleGraph k → OrderedClique S.graph.toSimpleGraph k)
    (href : ∀ s, (refRep s).toUnoriented = s) (f : WeightedL2Cochain S k hk)
    (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    (colorUnitary S c k hk f).toCochain s =
      ((colorSign (c ∘ (refRep s).1) : ℤ) : ℂ) * f.toCochain (refRep s) := by
  conv_lhs => rw [colorUnitary_toCochain, ← href s]
  exact isSkewCochain_apply_canonRep c (isSkewCochain_toCochain f) (refRep s)

/-- Complex vector subspace of skew-symmetric `k`-cochains on `G`. -/
def skewCochainSubmodule (G : SimpleGraph V) (k : ℕ) : Submodule ℂ (OrderedClique G k → ℂ) where
  carrier := { f | IsSkewCochain G k f }
  zero_mem' := isSkewCochain_zero G k
  add_mem' hf hg x π := by simp [hf x π, hg x π, mul_add]
  smul_mem' _ _ hf x π := by simp [hf x π, mul_left_comm]

/-- Complex vector subspace of symmetric `k`-cochains on `G`. -/
def symCochainSubmodule (G : SimpleGraph V) (k : ℕ) : Submodule ℂ (OrderedClique G k → ℂ) where
  carrier := { f | IsSymCochain G k f }
  zero_mem' _ _ := rfl
  add_mem' hf hg x π := by simp [hf x π, hg x π]
  smul_mem' _ _ hf x π := by simp [hf x π]

/-- **Remark 5.6 obstruction** (`rem:unitary-correction`): no linear bijections `T₀, T₁, T₂`
between skew and symmetric cochains on `triangleFlagComplex` intertwine `coboundary` with
`symCoboundary`. -/
theorem no_unitary_intertwining_symCoboundary :
    ¬ ∃ (T₀ : skewCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 0 ≃ₗ[ℂ]
          symCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 0)
        (T₁ : skewCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 1 ≃ₗ[ℂ]
          symCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 1)
        (T₂ : skewCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 2 ≃ₗ[ℂ]
          symCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 2),
      (∀ f, (T₁ ⟨coboundary _ 0 f.1, isSkewCochain_coboundary f.2⟩).1 =
          symCoboundary _ 0 (T₀ f).1) ∧
      (∀ f, (T₂ ⟨coboundary _ 1 f.1, isSkewCochain_coboundary f.2⟩).1 =
          symCoboundary _ 1 (T₁ f).1) := by
  rintro ⟨T₀, T₁, T₂, h01, h12⟩
  let constOne : symCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 0 :=
    ⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩
  let f₀ := T₀.symm constOne
  let f₁ : skewCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 1 :=
    ⟨coboundary _ 0 f₀.1, isSkewCochain_coboundary f₀.2⟩
  let f₂ : skewCochainSubmodule triangleFlagComplex.graph.toSimpleGraph 2 :=
    ⟨coboundary _ 1 f₁.1, isSkewCochain_coboundary f₁.2⟩
  have hf₂0 : f₂ = 0 := Subtype.ext (coboundary_comp_coboundary _ 0 f₀.1)
  have hzero : (T₂ f₂).1 = 0 := by rw [hf₂0, map_zero]; rfl
  have hinter : (T₂ f₂).1 = symCoboundary _ 1 (symCoboundary _ 0 (fun _ ↦ 1)) := by
    rw [h12 f₁, h01 f₀]; simp [f₀, constOne]
  have hG : triangleFlagComplex.graph.toSimpleGraph = (⊤ : SimpleGraph (Fin 3)) := by
    change (WeightedFlagComplex.unit (⊤ : SimpleGraph (Fin 3)) 2 _).graph.toSimpleGraph = ⊤
    rw [WeightedFlagComplex.unit_graph, WeightedGraph.unit_toSimpleGraph]
  have htrans : ∀ {G₁ G₂ : SimpleGraph (Fin 3)}, G₁ = G₂ →
      symCoboundary G₁ 1 (symCoboundary G₁ 0 (fun _ ↦ 1)) = 0 →
      symCoboundary G₂ 1 (symCoboundary G₂ 0 (fun _ ↦ 1)) = 0 := by
    rintro G₁ _ rfl h; exact h
  exact symCoboundary_comp_symCoboundary_ne_zero_witness
    (htrans hG (hzero.symm.trans hinter).symm)

end RemarkUnitaryCorrection

/-! ### 5. Examples 1–3 and Figure `fig:color-triangle` -/

noncomputable section ExamplesAndFigure

/-- Concrete `3`-coloring of `triangleFlagComplex` (`fig:color-triangle`). -/
def triangleColoring : triangleFlagComplex.graph.toSimpleGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk id fun {a b} hab ↦ by
    change (WeightedFlagComplex.unit (⊤ : SimpleGraph (Fin 3)) 2 _).graph.toSimpleGraph.Adj a b
      at hab
    rwa [WeightedFlagComplex.unit_graph, WeightedGraph.unit_toSimpleGraph, SimpleGraph.top_adj]
      at hab

theorem adj_triangle {a b : Fin 3} (hab : a ≠ b) :
    triangleFlagComplex.graph.toSimpleGraph.Adj a b := by
  change (WeightedFlagComplex.unit (⊤ : SimpleGraph (Fin 3)) 2 _).graph.toSimpleGraph.Adj a b
  rwa [WeightedFlagComplex.unit_graph, WeightedGraph.unit_toSimpleGraph, SimpleGraph.top_adj]

/-- Color-ordered `2`-clique `[0, 1, 2]` (`fig:color-triangle`). -/
def triangleClique012 : OrderedClique triangleFlagComplex.graph.toSimpleGraph 2 :=
  ⟨![0, 1, 2], fun i j hij ↦ adj_triangle (by fin_cases i <;> fin_cases j <;> simp_all)⟩

/-- Orientation-flipped `2`-clique `[1, 0, 2]` (`fig:color-triangle`). -/
def triangleClique102 : OrderedClique triangleFlagComplex.graph.toSimpleGraph 2 :=
  ⟨![1, 0, 2], fun i j hij ↦ adj_triangle (by fin_cases i <;> fin_cases j <;> simp_all)⟩

/-- Unoriented `2`-simplex of the `3`-colored triangle (`fig:color-triangle`). -/
def triangleSimplex : UnorientedSimplex triangleFlagComplex.graph.toSimpleGraph 2 :=
  triangleClique012.toUnoriented

/-- Canonical bottom edge `[0, 1]` (`fig:color-triangle`). -/
def triangleEdge01 : OrderedClique triangleFlagComplex.graph.toSimpleGraph 1 :=
  ⟨![0, 1], fun i j hij ↦ adj_triangle (by fin_cases i <;> fin_cases j <;> simp_all)⟩

theorem triangleClique102_eq_swap :
    triangleClique102 = triangleClique012.permute (Equiv.swap 0 1) := by
  ext i; fin_cases i <;> rfl

theorem canonRep_triangleSimplex :
    canonRep triangleColoring triangleSimplex = triangleClique012 := by
  refine ((eq_canonRep_iff triangleColoring).mpr ⟨rfl, fun i j hij ↦ ?_⟩).symm
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hij

theorem canonOrderedClique_triangleClique102 :
    canonOrderedClique triangleColoring triangleClique102 = triangleClique012 := by
  rw [triangleClique102_eq_swap, canonOrderedClique_permute,
    ← canonRep_toUnoriented_eq triangleColoring triangleClique012]
  change canonRep triangleColoring triangleSimplex = triangleClique012
  exact canonRep_triangleSimplex

theorem canonRep_triangleEdge01 :
    canonRep triangleColoring triangleEdge01.toUnoriented = triangleEdge01 := by
  refine ((eq_canonRep_iff triangleColoring).mpr ⟨rfl, fun i j hij ↦ ?_⟩).symm
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hij

theorem colorSign_triangleClique012 : colorSign (triangleColoring ∘ triangleClique012.1) = 1 :=
  colorSign_of_strictMono fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hij

theorem colorSign_triangleClique102 :
    colorSign (triangleColoring ∘ triangleClique102.1) = -1 := by
  have heq : triangleColoring ∘ triangleClique102.1 =
      (triangleColoring ∘ triangleClique012.1) ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [heq,
    colorSign_comp_perm (coloring_injective_on_clique triangleColoring triangleClique012.2),
    colorSign_triangleClique012, Equiv.Perm.sign_swap (by decide)]; norm_num

theorem colorUnitary_triangle_eq (f : WeightedL2Cochain triangleFlagComplex 2 (le_refl 2)) :
    (colorUnitary triangleFlagComplex triangleColoring 2 (le_refl 2) f).toCochain
      triangleSimplex = f.toCochain triangleClique012 := by
  rw [colorUnitary_toCochain, canonRep_triangleSimplex]

theorem colorUnitary_triangle_flip (f : WeightedL2Cochain triangleFlagComplex 2 (le_refl 2)) :
    (colorUnitary triangleFlagComplex triangleColoring 2 (le_refl 2) f).toCochain
      triangleClique102.toUnoriented = -f.toCochain triangleClique102 := by
  have hun : triangleClique102.toUnoriented = triangleSimplex := by
    rw [triangleClique102_eq_swap, OrderedClique.toUnoriented_permute]; rfl
  rw [hun, colorUnitary_triangle_eq, triangleClique102_eq_swap,
    isSkewCochain_toCochain f triangleClique012 (Equiv.swap 0 1),
    Equiv.Perm.sign_swap (by decide)]; simp

/-- Example 2: canonical edge orientation runs from smaller color to larger color. -/
theorem bipartite_canonRep_lt {V C : Type*} {G : SimpleGraph V} [LinearOrder C]
    (c : G.Coloring C) (s : UnorientedSimplex G 1) :
    c ((canonRep c s).1 0) < c ((canonRep c s).1 1) :=
  strictMono_comp_canonRep c s (by decide : (0 : Fin 2) < 1)

/-- Example 2 (bipartite graphs): canonical edge orientation runs from color `0` to color `1`. -/
theorem bipartite_fin2_canonRep_colors {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (s : UnorientedSimplex G 1) :
    c ((canonRep c s).1 0) = 0 ∧ c ((canonRep c s).1 1) = 1 := by
  have h0 : (c ((canonRep c s).1 0)).1 < (c ((canonRep c s).1 1)).1 := bipartite_canonRep_lt c s
  have h1 := (c ((canonRep c s).1 1)).isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem bipartite_colorUnitary_edge_pos {V : Type*} {n : ℕ} (S : WeightedFlagComplex V n)
    (hn : 1 ≤ n) (c : S.graph.toSimpleGraph.Coloring (Fin 2)) (f : WeightedL2Cochain S 1 hn)
    (e : OrderedClique S.graph.toSimpleGraph 1) (he : c (e.1 0) < c (e.1 1)) :
    (colorUnitary S c 1 hn f).toCochain e.toUnoriented = f.toCochain e := by
  have hsm : StrictMono (c ∘ e.1) := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  rw [colorUnitary_toCochain, ((eq_canonRep_iff c).mpr ⟨rfl, hsm⟩).symm]

theorem bipartite_colorUnitary_edge_neg {V : Type*} {n : ℕ} (S : WeightedFlagComplex V n)
    (hn : 1 ≤ n) (c : S.graph.toSimpleGraph.Coloring (Fin 2)) (f : WeightedL2Cochain S 1 hn)
    (e : OrderedClique S.graph.toSimpleGraph 1) (he : c (e.1 1) < c (e.1 0)) :
    (colorUnitary S c 1 hn f).toCochain e.toUnoriented = -f.toCochain e := by
  let e' := e.permute (Equiv.swap 0 1)
  have hsm : StrictMono (c ∘ e'.1) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [e']
  have hc : canonRep c e.toUnoriented = e' :=
    ((eq_canonRep_iff c).mpr ⟨OrderedClique.toUnoriented_permute e (Equiv.swap 0 1), hsm⟩).symm
  rw [colorUnitary_toCochain, hc, isSkewCochain_toCochain f e (Equiv.swap 0 1),
    Equiv.Perm.sign_swap (by decide)]; simp

/-- Example 3: a `(Fin p)`-colorable graph has no `k`-cliques for `p ≤ k`. -/
theorem isEmpty_orderedClique_of_coloring {V : Type*} {G : SimpleGraph V} {p k : ℕ}
    (c : G.Coloring (Fin p)) (hpk : p ≤ k) : IsEmpty (OrderedClique G k) :=
  ⟨fun x ↦ absurd (card_le_of_clique_coloring c x.2) (by omega)⟩

/-- Example 3: a `(Fin p)`-colorable graph has no unoriented `k`-simplices for `p ≤ k`. -/
theorem isEmpty_unorientedSimplex_of_coloring {V : Type*} {G : SimpleGraph V} {p k : ℕ}
    (c : G.Coloring (Fin p)) (hpk : p ≤ k) : IsEmpty (UnorientedSimplex G k) :=
  ⟨fun s ↦ by obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective G k s
              exact (isEmpty_orderedClique_of_coloring c hpk).false x⟩

/-- Example 3: `\ell^2_{\mathrm{can}}(m_k)` is `Subsingleton` when `p ≤ k` on a
`(Fin p)`-colorable complex. -/
theorem subsingleton_canonicalL2Cochain_of_coloring {V : Type*} {n p k : ℕ}
    (S : WeightedFlagComplex V n) (hk : k ≤ n) (c : S.graph.toSimpleGraph.Coloring (Fin p))
    (hpk : p ≤ k) : Subsingleton (CanonicalL2Cochain S k hk) := by
  have hemp := isEmpty_unorientedSimplex_of_coloring c hpk
  exact ⟨fun _ _ ↦ CanonicalL2Cochain.ext (lp.ext (funext fun s ↦ (hemp.false s).elim))⟩

end ExamplesAndFigure
end Papers.arxiv_2510_15546
