module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.LoopWitt
public import Papers.arxiv_2509_24574.WhittakerGeneral

/-!
# PBW Basis Coordinates and Shifted Commutator Actions on Universal Whittaker Modules

Formalization of the PBW basis representation and shifted commutator expansions used in
Sections 3–5 of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Definitions and Results

* `pbwBasisVec`: the PBW basis of `UniversalWhittakerModule a φ` induced by ordered bases `e_b`
  of a complementary submodule `b : Submodule ℂ L` (`IsCompl b (a : Submodule ℂ L)`) and `e_a`
  of `a`, via `LieSubalgebra.relativePBWBasis`.
* `exists_pbwGt_max_of_ne_zero`: existence of a unique `pbwGt`-maximum PBW basis element in the
  support of any nonzero vector in `UniversalWhittakerModule a φ` (when `ι_b = PBWMode R`).
* `shifted_smul_pbwMonomial`: exact Leibniz commutator expansion for
  `(ι x - φ(x)) • (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w • whittakerGen a φ)` when `x ∈ a`.
* `pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt`: sorting an arbitrary generator word
  `w : List (PBWMode R)` equals the corresponding ordered PBW basis element plus a linear
  combination of strictly shorter PBW basis elements.
* `shifted_smul_pbwMonomial_eq_sum_add_pbwSpanLt`: when `[x, e_b y] ∈ a` and
  `[[x, e_b y], e_b y'] ∈ a`, extracts the exact degree-`w.length - 1` term of
  `(ι x - φ(x)) • (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w • whittakerGen a φ)`.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section PBWBasisVec

private lemma iota_smul_whittakerGen {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) (x : a) :
    UniversalEnvelopingAlgebra.ι ℂ (x : L) • whittakerGen a φ =
      φ.apply x • whittakerGen a φ := by
  simpa [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] using
    whittakerGen_mem_whittakerSpace a φ x

private lemma map_incl_smul_whittakerGen {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) (ua : UniversalEnvelopingAlgebra ℂ a) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl ua • whittakerGen a φ =
      φ.toAlgebraHom ua • whittakerGen a φ := by
  induction ua using induction_ι with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, algebraMap_smul]
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, φ.toAlgebraHom_ι]
    exact iota_smul_whittakerGen a φ x
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, add_smul, add_smul, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, mul_smul, ih₂, smul_comm, ih₁, mul_smul,
      smul_comm (φ.toAlgebraHom u₂) (φ.toAlgebraHom u₁)]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
variable {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
variable {ι_b ι_a : Type*} [LinearOrder ι_b] [LinearOrder ι_a]
variable (e_b : Module.Basis ι_b ℂ b) (e_a : Module.Basis ι_a ℂ a)

/-- Linear equivalence `(ι_b →₀ ℕ) →₀ ℂ ≃ₗ[ℂ] UniversalWhittakerModule a φ` sending
`Finsupp.single α 1` to the ordered PBW monomial `pbwMonomial ℂ L (fun i ↦ (e_b i : L))
(α.toMultiset.sort (· ≤ ·)) • whittakerGen a φ`. -/
noncomputable def pbwSubmoduleEquiv :
    ((ι_b →₀ ℕ) →₀ ℂ) ≃ₗ[ℂ] UniversalWhittakerModule a φ :=
  let U := UniversalEnvelopingAlgebra ℂ L
  let Ua := UniversalEnvelopingAlgebra ℂ a
  let relB : Module.Basis ((ι_b →₀ ℕ) × (ι_a →₀ ℕ)) ℂ U :=
    LieSubalgebra.relativePBWBasis a hcompl e_b e_a
  let psi : U →ₗ[ℂ] ((ι_b →₀ ℕ) →₀ ℂ) :=
    relB.constr ℂ fun p ↦ φ.toAlgebraHom (e_a.pbwBasis p.2) • Finsupp.single p.1 1
  have hpsi_rel : ∀ (α : ι_b →₀ ℕ) (β : ι_a →₀ ℕ),
      psi (relB (α, β)) = φ.toAlgebraHom (e_a.pbwBasis β) • Finsupp.single α 1 :=
    fun α β ↦ Module.Basis.constr_basis relB ℂ _ (α, β)
  have hpsi_mul : ∀ (α : ι_b →₀ ℕ) (ua : Ua),
      psi (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) *
        TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl ua) =
        φ.toAlgebraHom ua • Finsupp.single α 1 := by
    intro α ua
    have hua : ua = ∑ β ∈ (e_a.pbwBasis.repr ua).support,
        (e_a.pbwBasis.repr ua β) • e_a.pbwBasis β := by
      conv_lhs => rw [← e_a.pbwBasis.linearCombination_repr ua, Finsupp.linearCombination_apply]
      rfl
    rw [hua]
    simp only [Finset.mul_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, Algebra.mul_smul_comm, map_smul, map_smul, smul_assoc]
    congr 1
    rw [← LieSubalgebra.relativePBWBasis_apply a hcompl e_b e_a α β]
    exact hpsi_rel α β
  let K : Submodule U U :=
    { carrier := {u : U | ∀ w : U, psi (w * u) = 0}
      zero_mem' := fun w ↦ by simp
      add_mem' := fun {u₁ u₂} h₁ h₂ w ↦ by rw [mul_add, map_add, h₁ w, h₂ w, add_zero]
      smul_mem' := fun c {u} h w ↦ by
        change psi (w * (c * u)) = 0
        rw [← mul_assoc]
        exact h (w * c) }
  have hrel_expand : ∀ u : U,
      u = ∑ p ∈ (relB.repr u).support, (relB.repr u p) • relB p := fun u ↦ by
    conv_lhs => rw [← relB.linearCombination_repr u, Finsupp.linearCombination_apply]
    rfl
  have hle : whittakerLeftIdeal a φ ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩ w
    rw [hrel_expand w, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [smul_mul_assoc, map_smul]
    have hfactor :
        relB p * (UniversalEnvelopingAlgebra.ι ℂ (x : L) - algebraMap ℂ U (φ.apply x)) =
          pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (p.1.toMultiset.sort (· ≤ ·)) *
            TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl
              (e_a.pbwBasis p.2 *
                (UniversalEnvelopingAlgebra.ι ℂ x - algebraMap ℂ Ua (φ.apply x))) := by
      rw [LieSubalgebra.relativePBWBasis_apply, map_mul, map_sub,
        TauCeti.UniversalEnvelopingAlgebra.map_ι, AlgHom.commutes, mul_assoc]
      rfl
    rw [hfactor, hpsi_mul, map_mul, map_sub, φ.toAlgebraHom_ι, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self, mul_zero, zero_smul, smul_zero]
  have hker : ∀ u ∈ whittakerLeftIdeal a φ, psi u = 0 := fun u hu ↦ by
    simpa using hle hu 1
  let invMap : UniversalWhittakerModule a φ →ₗ[ℂ] ((ι_b →₀ ℕ) →₀ ℂ) :=
    ((whittakerLeftIdeal a φ).restrictScalars ℂ).liftQ psi
      (fun u hu ↦ LinearMap.mem_ker.mpr (hker u hu))
  let fwdMap : ((ι_b →₀ ℕ) →₀ ℂ) →ₗ[ℂ] UniversalWhittakerModule a φ :=
    Finsupp.lsum ℂ fun α : ι_b →₀ ℕ ↦
      LinearMap.id.smulRight
        (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • whittakerGen a φ)
  LinearEquiv.ofLinearMap fwdMap invMap
    (by
      apply LinearMap.ext
      intro m
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      let mkL : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] UniversalWhittakerModule a φ :=
        ((whittakerLeftIdeal a φ).restrictScalars ℂ).mkQ
      change (fwdMap ∘ₗ invMap) (mkL u) = mkL u
      conv_lhs => rw [hrel_expand u]
      conv_rhs => rw [hrel_expand u]
      rw [map_sum mkL, map_sum (fwdMap ∘ₗ invMap)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul mkL, map_smul (fwdMap ∘ₗ invMap)]
      congr 1
      change fwdMap (psi (relB p)) = Submodule.Quotient.mk (relB p)
      rw [hpsi_rel, map_smul, LieSubalgebra.relativePBWBasis_apply, ← smul_whittakerGen]
      change φ.toAlgebraHom (e_a.pbwBasis p.2) • fwdMap (Finsupp.single p.1 1) =
        (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (p.1.toMultiset.sort (· ≤ ·)) *
          TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl (e_a.pbwBasis p.2)) •
          whittakerGen a φ
      have hfwd_single : fwdMap (Finsupp.single p.1 1) =
          pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (p.1.toMultiset.sort (· ≤ ·)) •
            whittakerGen a φ := by
        simp [fwdMap]
      rw [hfwd_single, smul_comm, mul_smul, map_incl_smul_whittakerGen])
    (by
      apply Finsupp.lhom_ext'
      intro α
      apply LinearMap.ext_ring
      change invMap (fwdMap (Finsupp.single α 1)) = Finsupp.single α 1
      have hfwd_single : fwdMap (Finsupp.single α 1) =
          pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) •
            whittakerGen a φ := by
        simp [fwdMap]
      rw [hfwd_single]
      change psi (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) * 1) =
        Finsupp.single α 1
      rw [← map_one (TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl), hpsi_mul, map_one,
        one_smul])

/-- The PBW basis of `UniversalWhittakerModule a φ` induced by ordered bases `e_b` of a
complementary submodule `b` and `e_a` of `a`. -/
noncomputable def pbwBasisVec :
    Module.Basis (ι_b →₀ ℕ) ℂ (UniversalWhittakerModule a φ) :=
  Module.Basis.ofRepr (pbwSubmoduleEquiv a φ hcompl e_b e_a).symm

theorem pbwBasisVec_apply (α : ι_b →₀ ℕ) :
    pbwBasisVec a φ hcompl e_b e_a α =
      pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • whittakerGen a φ := by
  change (pbwSubmoduleEquiv a φ hcompl e_b e_a) (Finsupp.single α 1) = _
  dsimp only [pbwSubmoduleEquiv]
  change (Finsupp.lsum ℂ fun α : ι_b →₀ ℕ ↦
    LinearMap.id.smulRight
      (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • whittakerGen a φ))
    (Finsupp.single α 1) = _
  simp

@[simp]
theorem pbwBasisVec_zero :
    pbwBasisVec a φ hcompl e_b e_a 0 = whittakerGen a φ := by
  simp [pbwBasisVec_apply, Finsupp.toMultiset_zero, pbwMonomial_nil]

/-- Every element of `UniversalWhittakerModule a φ` expands as a finite linear combination of
`pbwBasisVec` over its coordinate support. -/
theorem eq_sum_pbwBasisVec (v : UniversalWhittakerModule a φ) :
    v = ∑ α ∈ ((pbwBasisVec a φ hcompl e_b e_a).repr v).support,
      ((pbwBasisVec a φ hcompl e_b e_a).repr v α) • pbwBasisVec a φ hcompl e_b e_a α := by
  conv_lhs =>
    rw [← (pbwBasisVec a φ hcompl e_b e_a).linearCombination_repr v,
      Finsupp.linearCombination_apply]
  rfl

/-- In `UniversalWhittakerModule a φ`, if a finite sum of distinct `pbwBasisVec` terms vanishes,
every coefficient is zero. -/
theorem pbwBasisVec_linearIndependent :
    LinearIndependent ℂ (pbwBasisVec a φ hcompl e_b e_a) :=
  (pbwBasisVec a φ hcompl e_b e_a).linearIndependent

end PBWBasisVec

section PBWModeMax

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
variable {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
variable {R ι_a : Type*} [LinearOrder R] [LinearOrder ι_a]
variable (e_b : Module.Basis (PBWMode R) ℂ b) (e_a : Module.Basis ι_a ℂ a)

/-- Any nonempty finite set of PBW multi-indices `PBWMode R →₀ ℕ` has a unique `pbwGt`-maximum. -/
theorem exists_pbwGt_max_of_nonempty {S : Finset (PBWMode R →₀ ℕ)} (hS : S.Nonempty) :
    ∃ α₀ ∈ S, ∀ α ∈ S, α ≠ α₀ → pbwGt α₀ α := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert x s hx ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨y, hyS, hy_max⟩ := ih hs
      have hxy : x ≠ y := fun h ↦ hx (h ▸ hyS)
      rcases pbwGt_trichotomous x y with hgt | heq | hlt
      · refine ⟨x, Finset.mem_insert_self x s, fun α hα hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hαs
        · exact absurd rfl hne
        · by_cases hαy : α = y
          · subst hαy; exact hgt
          · exact pbwGt_trans hgt (hy_max α hαs hαy)
      · exact absurd heq hxy
      · refine ⟨y, Finset.mem_insert_of_mem hyS, fun α hα hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hαs
        · exact hlt
        · exact hy_max α hαs hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨x, Finset.mem_singleton_self x, fun α hα hne ↦ ?_⟩
      exact absurd (Finset.mem_singleton.mp hα) hne

/-- Any nonzero vector in `UniversalWhittakerModule a φ` has a unique `pbwGt`-maximum PBW basis
element in its coordinate support. -/
theorem exists_pbwGt_max_of_ne_zero {v : UniversalWhittakerModule a φ} (hv : v ≠ 0) :
    ∃ α₀ ∈ ((pbwBasisVec a φ hcompl e_b e_a).repr v).support,
      ∀ α ∈ ((pbwBasisVec a φ hcompl e_b e_a).repr v).support, α ≠ α₀ → pbwGt α₀ α := by
  have hsupp : ((pbwBasisVec a φ hcompl e_b e_a).repr v).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, ne_eq, LinearEquiv.map_eq_zero_iff]
    exact hv
  exact exists_pbwGt_max_of_nonempty hsupp

end PBWModeMax

section CommutatorExpansion

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- Fundamental commutator identity in `UniversalEnvelopingAlgebra ℂ L`:
`(ι x - c) * ι y = ι y * (ι x - c) + ι ⁅x, y⁆`. -/
theorem sub_algebraMap_mul_ι (x y : L) (c : ℂ) :
    (UniversalEnvelopingAlgebra.ι ℂ x - algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) c) *
        UniversalEnvelopingAlgebra.ι ℂ y =
      UniversalEnvelopingAlgebra.ι ℂ y *
          (UniversalEnvelopingAlgebra.ι ℂ x - algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) c) +
        UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ := by
  have hcomm : algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) c *
      UniversalEnvelopingAlgebra.ι ℂ y =
      UniversalEnvelopingAlgebra.ι ℂ y *
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) c :=
    Algebra.commutes c (UniversalEnvelopingAlgebra.ι ℂ y)
  have hlie : UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x =
      UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
  rw [sub_mul, mul_sub, hcomm, ← hlie]
  abel

variable (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
variable {ι : Type*} (f : ι → L)

/-- Exact Leibniz commutator expansion of `(ι x - φ(x))` acting on a generator word
`pbwMonomial ℂ L f w • whittakerGen a φ` for `x ∈ a`. -/
theorem shifted_smul_pbwMonomial {x : L} (hx : x ∈ a) (w : List ι) :
    (UniversalEnvelopingAlgebra.ι ℂ x -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply ⟨x, hx⟩)) •
      (pbwMonomial ℂ L f w • whittakerGen a φ) =
      ∑ j : Fin w.length,
        pbwMonomial ℂ L f (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ ⁅x, f (w.get j)⁆ •
            (pbwMonomial ℂ L f (w.drop (j + 1)) • whittakerGen a φ)) := by
  induction w with
  | nil =>
    rw [pbwMonomial_nil, one_smul, sub_smul, algebraMap_smul,
      iota_smul_whittakerGen a φ ⟨x, hx⟩, sub_self]
    simp
  | cons y ws ih =>
    simp only [pbwMonomial_cons, List.length_cons]
    rw [← mul_smul, ← mul_assoc, sub_algebraMap_mul_ι, add_mul, add_smul, mul_smul, mul_smul,
      add_comm, Fin.sum_univ_succ, ih]
    congr 1
    · simp only [Fin.val_zero, List.take_zero, pbwMonomial_nil, one_smul, List.get_eq_getElem,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero, mul_smul]
    · have hdist : ∀ s : Finset (Fin ws.length),
          UniversalEnvelopingAlgebra.ι ℂ (f y) •
            (∑ j ∈ s,
              pbwMonomial ℂ L f (ws.take j) •
                (UniversalEnvelopingAlgebra.ι ℂ ⁅x, f (ws.get j)⁆ •
                  (pbwMonomial ℂ L f (ws.drop (j + 1)) • whittakerGen a φ))) =
          ∑ j ∈ s,
            UniversalEnvelopingAlgebra.ι ℂ (f y) •
              (pbwMonomial ℂ L f (ws.take j) •
                (UniversalEnvelopingAlgebra.ι ℂ ⁅x, f (ws.get j)⁆ •
                  (pbwMonomial ℂ L f (ws.drop (j + 1)) • whittakerGen a φ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ihs => rw [Finset.sum_insert hj, Finset.sum_insert hj, smul_add, ihs]
      rw [show (∑ j : Fin ws.length,
          pbwMonomial ℂ L f (ws.take j) •
            (UniversalEnvelopingAlgebra.ι ℂ ⁅x, f (ws.get j)⁆ •
              (pbwMonomial ℂ L f (ws.drop (j + 1)) • whittakerGen a φ))) =
          ∑ j ∈ (Finset.univ : Finset (Fin ws.length)),
            pbwMonomial ℂ L f (ws.take j) •
              (UniversalEnvelopingAlgebra.ι ℂ ⁅x, f (ws.get j)⁆ •
                (pbwMonomial ℂ L f (ws.drop (j + 1)) • whittakerGen a φ)) from rfl,
        hdist Finset.univ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.get_eq_getElem,
        List.getElem_cons_succ, List.drop_succ_cons, pbwMonomial_cons, mul_smul]

end CommutatorExpansion

section WordSorting

private lemma pairwise_perm_eq {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, h => absurd h.length_eq (by simp)
  | a :: l₁, b :: l₂, hp₁, hp₂, hperm => by
    have hab : a = b := by
      have ha_mem : a ∈ b :: l₂ := hperm.subset (List.mem_cons_self ..)
      have hb_mem : b ∈ a :: l₁ := hperm.symm.subset (List.mem_cons_self ..)
      have h1 : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb₁
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₁).1 b hb₁
      have h2 : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha₂
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₂).1 a ha₂
      exact le_antisymm h1 h2
    subst hab
    congr 1
    exact pairwise_perm_eq (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
      ((List.perm_cons a).mp hperm)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
variable {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
variable {R ι_a : Type*} [LinearOrder R] [LinearOrder ι_a]
variable (e_b : Module.Basis (PBWMode R) ℂ b) (e_a : Module.Basis ι_a ℂ a)

/-- Submodule spanned by `pbwBasisVec` elements of total length strictly less than `k`. -/
noncomputable def pbwSpanLt (k : ℕ) : Submodule ℂ (UniversalWhittakerModule a φ) :=
  Submodule.span ℂ {v | ∃ β : PBWMode R →₀ ℕ,
    lth β < k ∧ v = pbwBasisVec a φ hcompl e_b e_a β}

theorem pbwBasisVec_mem_pbwSpanLt {β : PBWMode R →₀ ℕ} {k : ℕ} (hβ : lth β < k) :
    pbwBasisVec a φ hcompl e_b e_a β ∈ pbwSpanLt a φ hcompl e_b e_a k :=
  Submodule.subset_span ⟨β, hβ, rfl⟩

theorem pbwSpanLt_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    pbwSpanLt a φ hcompl e_b e_a k₁ ≤ pbwSpanLt a φ hcompl e_b e_a k₂ := by
  refine Submodule.span_mono ?_
  rintro v ⟨β, hβ, rfl⟩
  exact ⟨β, lt_of_lt_of_le hβ hk, rfl⟩

/-- Induction principle for elements of `pbwSpanLt a φ hcompl e_b e_a k`. -/
theorem pbwSpanLt_induction {k : ℕ}
    {p : UniversalWhittakerModule a φ → Prop}
    (hbasis : ∀ β : PBWMode R →₀ ℕ, lth β < k → p (pbwBasisVec a φ hcompl e_b e_a β))
    (hzero : p 0)
    (hadd : ∀ v₁ v₂, p v₁ → p v₂ → p (v₁ + v₂))
    (hsmul : ∀ (c : ℂ) v, p v → p (c • v))
    {v : UniversalWhittakerModule a φ} (hv : v ∈ pbwSpanLt a φ hcompl e_b e_a k) :
    p v := by
  refine Submodule.span_induction (p := fun w _ ↦ p w) ?_ hzero
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ hadd v₁ v₂ hv₁ hv₂)
    (fun c w _ hw ↦ hsmul c w hw) hv
  rintro _ ⟨β, hβ, rfl⟩
  exact hbasis β hβ

/-- Sorting an arbitrary `PBWMode R` word `w` in `L` and acting on `whittakerGen a φ` yields
`pbwBasisVec (Multiset.toFinsupp (w : Multiset (PBWMode R)))` plus an element of
`pbwSpanLt w.length`. -/
theorem pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (w : List (PBWMode R)) :
    ∃ err ∈ pbwSpanLt a φ hcompl e_b e_a w.length,
      pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w • whittakerGen a φ =
        pbwBasisVec a φ hcompl e_b e_a
          (Multiset.toFinsupp (w : Multiset (PBWMode R))) + err := by
  let α : PBWMode R →₀ ℕ := Multiset.toFinsupp (w : Multiset (PBWMode R))
  have hperm : (α.toMultiset.sort (· ≤ ·)).Perm w := by
    dsimp only [α]
    rw [Multiset.toFinsupp_toMultiset]
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (w : Multiset (PBWMode R)) (· ≤ ·))
  have hp1 : (α.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort α.toMultiset (· ≤ ·)
  have hp2 : (w.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) w
  have hperm12 : (α.toMultiset.sort (· ≤ ·)).Perm (w.insertionSort (· ≤ ·)) :=
    hperm.trans (List.perm_insertionSort (· ≤ ·) w).symm
  have hsort_eq : α.toMultiset.sort (· ≤ ·) = w.insertionSort (· ≤ ·) :=
    pairwise_perm_eq hp1 hp2 hperm12
  have hbasis_α :
      pbwBasisVec a φ hcompl e_b e_a α =
        pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.insertionSort (· ≤ ·)) • whittakerGen a φ := by
    rw [pbwBasisVec_apply, hsort_eq]
  by_cases hw0 : w.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hw0
    refine ⟨0, (pbwSpanLt a φ hcompl e_b e_a 0).zero_mem, ?_⟩
    simp [pbwMonomial_nil]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hw0)
    let diff : UniversalEnvelopingAlgebra ℂ L :=
      pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w -
        pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.insertionSort (· ≤ ·))
    have hdiff_filt : diff ∈ pbwFiltration ℂ L k := by
      have hmem := pbwMonomial_sub_insertionSort_mem_pbwFiltrationPrevious ℂ L
        (· ≤ ·) (fun i ↦ (e_b i : L)) w
      rw [hk, Nat.add_comm 1 k, pbwFiltrationPrevious_succ] at hmem
      exact hmem
    let relB := LieSubalgebra.relativePBWBasis a hcompl e_b e_a
    have hdeg_le : ∀ p ∈ (relB.repr diff).support, p.1.degree + p.2.degree ≤ k :=
      (LieSubalgebra.mem_pbwFiltration_iff_relativePBWBasis_repr a hcompl e_b e_a).mp hdiff_filt
    have hdiff_smul : diff • whittakerGen a φ ∈ pbwSpanLt a φ hcompl e_b e_a w.length := by
      have hdiff_expand : diff = ∑ p ∈ (relB.repr diff).support,
          (relB.repr diff p) • relB p := by
        conv_lhs => rw [← relB.linearCombination_repr diff, Finsupp.linearCombination_apply]
        rfl
      rw [hdiff_expand, Finset.sum_smul]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [smul_assoc, LieSubalgebra.relativePBWBasis_apply, mul_smul,
        map_incl_smul_whittakerGen,
        smul_comm _ (φ.toAlgebraHom (e_a.pbwBasis p.2)),
        ← pbwBasisVec_apply a φ hcompl e_b e_a p.1]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      refine pbwBasisVec_mem_pbwSpanLt a φ hcompl e_b e_a ?_
      have h1 := hdeg_le p hp
      have h2 : lth p.1 = p.1.degree := rfl
      omega
    refine ⟨diff • whittakerGen a φ, hdiff_smul, ?_⟩
    rw [hbasis_α, ← add_smul]
    simp [diff]

/-- Left multiplication by `pbwMonomial ℂ L (fun i ↦ (e_b i : L)) u` maps `pbwSpanLt k` into
`pbwSpanLt (u.length + k)`. -/
theorem pbwMonomial_smul_mem_pbwSpanLt (u : List (PBWMode R)) {k : ℕ}
    {v : UniversalWhittakerModule a φ}
    (hv : v ∈ pbwSpanLt a φ hcompl e_b e_a k) :
    pbwMonomial ℂ L (fun i ↦ (e_b i : L)) u • v ∈
      pbwSpanLt a φ hcompl e_b e_a (u.length + k) := by
  induction u with
  | nil => simpa [pbwMonomial_nil] using hv
  | cons y ys ih =>
    simp only [pbwMonomial_cons, List.length_cons]
    rw [mul_smul]
    refine Submodule.span_induction (p := fun w _ ↦
        UniversalEnvelopingAlgebra.ι ℂ (e_b y : L) • w ∈
          pbwSpanLt a φ hcompl e_b e_a (ys.length + 1 + k)) ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨β, hβ, rfl⟩
      let wβ : List (PBWMode R) := y :: β.toMultiset.sort (· ≤ ·)
      have hwβ_len : wβ.length = lth β + 1 := by
        have hcard : (Finsupp.toMultiset β).card = lth β := Finsupp.card_toMultiset_eq_degree β
        simp only [wβ, List.length_cons, Multiset.length_sort, hcard]
      have hprod_eq :
          UniversalEnvelopingAlgebra.ι ℂ (e_b y : L) • pbwBasisVec a φ hcompl e_b e_a β =
            pbwMonomial ℂ L (fun i ↦ (e_b i : L)) wβ • whittakerGen a φ := by
        rw [pbwBasisVec_apply, ← mul_smul]
        simp only [wβ, pbwMonomial_cons]
      rw [hprod_eq]
      obtain ⟨err, herr_mem, hwβ_eq⟩ :=
        pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt a φ hcompl e_b e_a wβ
      rw [hwβ_eq]
      refine Submodule.add_mem _ ?_ (pbwSpanLt_mono a φ hcompl e_b e_a (by omega) herr_mem)
      refine pbwBasisVec_mem_pbwSpanLt a φ hcompl e_b e_a ?_
      have hlth : lth (Multiset.toFinsupp (wβ : Multiset (PBWMode R))) = wβ.length := by
        change (Multiset.toFinsupp (wβ : Multiset (PBWMode R))).degree = wβ.length
        rw [← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset, Multiset.coe_card]
      omega
    · simp
    · intro w₁ w₂ _ _ ih₁ ih₂
      rw [smul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro c w _ ihw
      rw [smul_comm]
      exact Submodule.smul_mem _ c ihw

/-- When `z ∈ a` and all iterated brackets of `z` along sublists of `u` remain inside `a`,
`(ι z - φ(z))` maps `pbwMonomial ℂ L (fun i ↦ (e_b i : L)) u • whittakerGen a φ` into
`pbwSpanLt u.length`. -/
theorem shifted_smul_pbwMonomial_mem_pbwSpanLt
    {z : L} (hz : z ∈ a) (u : List (PBWMode R))
    (hbr : ∀ l : List (PBWMode R), l.Sublist u →
      l.foldl (fun acc y ↦ ⁅acc, (e_b y : L)⁆) z ∈ a) :
    (UniversalEnvelopingAlgebra.ι ℂ z -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply ⟨z, hz⟩)) •
      (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) u • whittakerGen a φ) ∈
      pbwSpanLt a φ hcompl e_b e_a u.length := by
  induction u generalizing z with
  | nil =>
    rw [pbwMonomial_nil, one_smul, sub_smul, algebraMap_smul,
      iota_smul_whittakerGen a φ ⟨z, hz⟩, sub_self]
    exact (pbwSpanLt a φ hcompl e_b e_a 0).zero_mem
  | cons y ys ih =>
    simp only [pbwMonomial_cons, List.length_cons]
    rw [← mul_smul, ← mul_assoc, sub_algebraMap_mul_ι, add_mul, add_smul, mul_smul]
    refine Submodule.add_mem _ ?_ ?_
    · have hih := ih hz (fun l hl ↦ hbr l (List.Sublist.cons y hl))
      have h1 := pbwMonomial_smul_mem_pbwSpanLt a φ hcompl e_b e_a [y] hih
      rw [show [y].length + ys.length = ys.length + 1 by simp [Nat.add_comm]] at h1
      rw [mul_smul]
      simpa only [pbwMonomial_cons, pbwMonomial_nil, mul_one] using h1
    · have hw_mem : ⁅z, (e_b y : L)⁆ ∈ a := by
        simpa using hbr [y] (List.Sublist.cons_cons y (List.nil_sublist ys))
      let w_el : L := ⁅z, (e_b y : L)⁆
      let cw : ℂ := φ.apply ⟨w_el, hw_mem⟩
      have hsplit : UniversalEnvelopingAlgebra.ι ℂ w_el =
          (UniversalEnvelopingAlgebra.ι ℂ w_el -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cw) +
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cw :=
        (sub_add_cancel _ _).symm
      rw [mul_smul]
      change UniversalEnvelopingAlgebra.ι ℂ w_el •
        (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) ys • whittakerGen a φ) ∈ _
      rw [hsplit, add_smul, algebraMap_smul]
      refine Submodule.add_mem _ ?_ ?_
      · exact pbwSpanLt_mono a φ hcompl e_b e_a (Nat.le_succ _)
          (ih hw_mem (fun l hl ↦ hbr (y :: l) (List.Sublist.cons_cons y hl)))
      · obtain ⟨err, herr_mem, hys_eq⟩ :=
          pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt a φ hcompl e_b e_a ys
        rw [hys_eq, smul_add]
        refine Submodule.add_mem _ (Submodule.smul_mem _ cw ?_)
          (Submodule.smul_mem _ cw (pbwSpanLt_mono a φ hcompl e_b e_a (Nat.le_succ _) herr_mem))
        refine pbwBasisVec_mem_pbwSpanLt a φ hcompl e_b e_a ?_
        have hlth : lth (Multiset.toFinsupp (ys : Multiset (PBWMode R))) = ys.length := by
          change (Multiset.toFinsupp (ys : Multiset (PBWMode R))).degree = ys.length
          rw [← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset, Multiset.coe_card]
        omega

/-- When `x ∈ a` and all iterated brackets of `x` along sublists of `w` remain inside `a`,
`(ι x - φ(x))` maps `pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w • whittakerGen a φ` into
`pbwSpanLt w.length`, with explicit degree-`w.length - 1` part given by the scalar sum. -/
theorem shifted_smul_pbwMonomial_eq_sum_add_pbwSpanLt
    {x : L} (hx : x ∈ a) (w : List (PBWMode R))
    (hbr : ∀ l : List (PBWMode R), l.Sublist w →
      l.foldl (fun acc y ↦ ⁅acc, (e_b y : L)⁆) x ∈ a) :
    ∃ err ∈ pbwSpanLt a φ hcompl e_b e_a (w.length - 1),
      (UniversalEnvelopingAlgebra.ι ℂ x -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply ⟨x, hx⟩)) •
        (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w • whittakerGen a φ) =
        (∑ j : Fin w.length,
          φ.apply ⟨⁅x, (e_b (w.get j) : L)⁆,
            by simpa using hbr [w.get j] (List.singleton_sublist.mpr (List.get_mem w j))⟩ •
            pbwBasisVec a φ hcompl e_b e_a
              (Multiset.toFinsupp ((w.take j ++ w.drop (j + 1) : List (PBWMode R)) :
                Multiset (PBWMode R)))) + err := by
  rw [shifted_smul_pbwMonomial a φ (fun i ↦ (e_b i : L)) hx w]
  have hterm : ∀ j : Fin w.length,
      ∃ err_j ∈ pbwSpanLt a φ hcompl e_b e_a (w.length - 1),
        pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ ⁅x, (e_b (w.get j) : L)⁆ •
            (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.drop (j + 1)) • whittakerGen a φ)) =
          φ.apply ⟨⁅x, (e_b (w.get j) : L)⁆,
            by simpa using hbr [w.get j] (List.singleton_sublist.mpr (List.get_mem w j))⟩ •
            pbwBasisVec a φ hcompl e_b e_a
              (Multiset.toFinsupp ((w.take j ++ w.drop (j + 1) : List (PBWMode R)) :
                Multiset (PBWMode R))) + err_j := by
    intro j
    have hz_mem : ⁅x, (e_b (w.get j) : L)⁆ ∈ a := by
      simpa using hbr [w.get j] (List.singleton_sublist.mpr (List.get_mem w j))
    let z : L := ⁅x, (e_b (w.get j) : L)⁆
    let cz : ℂ := φ.apply ⟨z, hz_mem⟩
    let w' : List (PBWMode R) := w.take j ++ w.drop (j + 1)
    have htake_len : (w.take j).length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
    have hdrop_len : (w.drop (j + 1)).length = w.length - (j.1 + 1) := List.length_drop
    have hw'_len : w'.length = w.length - 1 := by
      simp only [w', List.length_append, htake_len, hdrop_len]
      omega
    have hsplit_ι : UniversalEnvelopingAlgebra.ι ℂ z =
        (UniversalEnvelopingAlgebra.ι ℂ z -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cz) +
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cz :=
      (sub_add_cancel _ _).symm
    have hdrop_br : ∀ l : List (PBWMode R), l.Sublist (w.drop (j + 1)) →
        l.foldl (fun acc y ↦ ⁅acc, (e_b y : L)⁆) z ∈ a := by
      intro l hl
      have hsub_w : (w.get j :: l).Sublist w := by
        have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp
        conv_rhs => rw [hw_split]
        exact List.Sublist.append (List.nil_sublist _) (List.Sublist.cons_cons _ hl)
      simpa [z] using hbr (w.get j :: l) hsub_w
    have hdrop_in_span :
        (UniversalEnvelopingAlgebra.ι ℂ z -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cz) •
          (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.drop (j + 1)) • whittakerGen a φ) ∈
          pbwSpanLt a φ hcompl e_b e_a (w.drop (j + 1)).length :=
      shifted_smul_pbwMonomial_mem_pbwSpanLt a φ hcompl e_b e_a hz_mem (w.drop (j + 1)) hdrop_br
    have hop_mem :
        pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.take j) •
          ((UniversalEnvelopingAlgebra.ι ℂ z -
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cz) •
            (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.drop (j + 1)) • whittakerGen a φ)) ∈
          pbwSpanLt a φ hcompl e_b e_a (w.length - 1) := by
      have h1 := pbwMonomial_smul_mem_pbwSpanLt a φ hcompl e_b e_a (w.take j) hdrop_in_span
      have hlen_eq : (w.take j).length + (w.drop (j + 1)).length = w.length - 1 := by omega
      rwa [hlen_eq] at h1
    obtain ⟨err_sort, herr_sort_mem, hw'_eq⟩ :=
      pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt a φ hcompl e_b e_a w'
    have hscalar_eq :
        pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.take j) •
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) cz •
            (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.drop (j + 1)) • whittakerGen a φ)) =
        cz • pbwBasisVec a φ hcompl e_b e_a (Multiset.toFinsupp (w' : Multiset (PBWMode R))) +
          cz • err_sort := by
      rw [algebraMap_smul, smul_comm _ cz, ← mul_smul, ← pbwMonomial_append]
      change cz • (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w' • whittakerGen a φ) = _
      rw [hw'_eq, smul_add]
    have hrem_mem : cz • err_sort ∈ pbwSpanLt a φ hcompl e_b e_a (w.length - 1) := by
      refine Submodule.smul_mem _ cz ?_
      rwa [hw'_len] at herr_sort_mem
    refine ⟨_ + _, Submodule.add_mem _ hop_mem hrem_mem, ?_⟩
    change pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.take j) •
        (UniversalEnvelopingAlgebra.ι ℂ z •
          (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (w.drop (j + 1)) • whittakerGen a φ)) = _
    conv_lhs => rw [hsplit_ι]
    rw [add_smul, smul_add, hscalar_eq]
    ac_rfl
  choose err_j herr_j_mem herr_j_eq using hterm
  refine ⟨∑ j : Fin w.length, err_j j, Submodule.sum_mem _ fun j _ ↦ herr_j_mem j, ?_⟩
  simp_rw [herr_j_eq, Finset.sum_add_distrib]

end WordSorting

end Papers.arxiv_2509_24574
