module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, Wenjuan Chen, "The
   logic of quasi MV star algebras", arXiv:2503.14081, https://arxiv.org/abs/2503.14081v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, and Wenjuan Chen,
"The logic of quasi-MV* algebras", arXiv:2503.14081 (v1), https://arxiv.org/abs/2503.14081v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2503_14081/README.md.
-/

public import Papers.arxiv_2503_14081.CartesianModels
public import Papers.arxiv_2503_14081.QuasiWajsbergStar

/-!
# Direct Products, Congruences, and Quotients of Quasi-Wajsberg* Algebras

This module formalizes the first part of Section 4 ("Direct products and congruences of
quasi-Wajsberg\* algebras", `main.tex` lines 1162–1253) of Lei Cai, Yingying Jiang, and Wenjuan
Chen, *"The logic of quasi-MV\* algebras"* (`arXiv:2503.14081v1`), under standard Lean axioms,
building on `QuasiWajsbergStarAlgebra`, `QuasiWajsbergStarCon`, `WajsbergStarAlgebra`, and
`cartesianSquareQWS`.

## Main declarations

- **Direct products and projection homomorphisms**:
  coordinate equations, `prod_qwsLe_iff`, `prod_isRegular_iff`, `pi_qwsLe_iff`,
  `pi_isRegular_iff`, `qwsFstHom`, `qwsSndHom`, `qwsProjHom`, and `qwsPiHom`.
- **Regular set `R(W)` memberships**:
  `qwsOne_mem_regularSet`, `qwsZero_mem_regularSet`, `qwsNeg_qwsOne_mem_regularSet`,
  `qwsImp_mem_regularSet`, and `qwsNeg_qwsImp_mem_regularSet`.
- **Congruences `μ` and `τ`, equivalence classes, and congruence calculus**:
  `existsUnique_congruence_mu`, `existsUnique_congruence_tau`, `qwsEquivClass`,
  `muCon_iff_qwsZero_imp_eq`, `muCon_inter_tauCon_eq_diagonal`, `muCon_inf_tauCon_eq`,
  `muTauChain`, `muTauGen`, `muTauGen_iff_transGen`, `comp_muCon_tauCon_muCon_eq_top`,
  `muTauGen_eq_top`, `muTauGen_eq_universal`, `transGen_muCon_or_tauCon_eq_top`,
  `equivClass_muCon_inter_tauCon_nonempty_iff`, `comp_muCon_tauCon_eq_top_iff`,
  `comp_muCon_tauCon_eq_top_iff_regular_or_flat`, and
  `not_comp_muCon_tauCon_eq_top_cartesianSquareQWS`.
- **Quotients `W / μ` and `W / τ` and direct-product embedding**:
  `toQuot_qwsOne`, `toQuot_qwsZero`, `qwsInf_toQuot`, `isRegularAlgebra_muQuotient_eq`,
  `existsUnique_wajsbergStarAlgebra_muQuotient`, `tauQuotient_qwsNeg_one`,
  `tauCon_qwsNeg_toQuot_one`, `tauQuotient_qwsSup_eq_zero`, `tauQuotient_qwsInf_eq_zero`,
  `tauQuotient_qwsImp_eq_zero`, `tauCon_toQuot_qwsSup`, `tauCon_toQuot_qwsInf`,
  `tauCon_toQuot_qwsImp`, `tauQuotient_zero_eq_one`, `tauQuotient_isFlat`,
  `subdirectEmbedHom_fst_surjective`, `subdirectEmbedHom_snd_surjective`, and
  `exists_wajsbergStar_prod_flat_embedding`.

## Source correspondence

Corresponds to Section 4 (`main.tex` lines 1162–1253) of
`main.tex` (`arXiv:2503.14081v1`):
- Binary and indexed direct products (`main.tex` lines 1165–1169, Corollary 4.1):
  `Prod.instQuasiWajsbergStarAlgebra`, `Pi.instQuasiWajsbergStarAlgebra`, coordinate equations,
  `prod_qwsLe_iff`, `prod_isRegular_iff`, `pi_qwsLe_iff`, `pi_isRegular_iff`, `qwsFstHom`,
  `qwsSndHom`, `qwsProjHom`, and `qwsPiHom`.
- Regular set `R(W)` (`main.tex` line 1172): `qwsOne_mem_regularSet`, `qwsZero_mem_regularSet`,
  `qwsNeg_qwsOne_mem_regularSet`, `qwsImp_mem_regularSet`, and `qwsNeg_qwsImp_mem_regularSet`.
- Proposition 4.2 (`\label{p0.1}`, `main.tex` lines 1175–1185): `existsUnique_congruence_mu` and
  `existsUnique_congruence_tau` (witnessed by `muCon` and `tauCon`).
- Proposition 4.3 (`\label{l0.5}`, `main.tex` lines 1187–1208):
  - `(1)` `muCon_iff_qwsZero_imp_eq`;
  - `(2)` `muCon_inter_tauCon_eq_diagonal` and `muCon_inf_tauCon_eq`;
  - `(3)` `muTauChain`, `muTauGen`, `muTauGen_iff_transGen`, `comp_muCon_tauCon_muCon_eq_top`,
    `muTauGen_eq_top`, `muTauGen_eq_universal`, and `transGen_muCon_or_tauCon_eq_top`;
  - `(4)` `equivClass_muCon_inter_tauCon_nonempty_iff`, `comp_muCon_tauCon_eq_top_iff`,
    `comp_muCon_tauCon_eq_top_iff_regular_or_flat`, and
    `not_comp_muCon_tauCon_eq_top_cartesianSquareQWS`.
- Equivalence classes and quotient `W / θ` (`main.tex` line 1210): `qwsEquivClass`,
  `mem_qwsEquivClass_iff`, `self_mem_qwsEquivClass`, `qwsEquivClass_eq_iff`, `toQuot_qwsOne`,
  `toQuot_qwsZero`, and `qwsInf_toQuot`.
- Proposition 4.4 (`\label{p0.2}`, `main.tex` lines 1212–1218): `isRegularAlgebra_muQuotient_eq`
  and `existsUnique_wajsbergStarAlgebra_muQuotient`.
- Lemma 4.5 (`\label{l0.6}`, `main.tex` lines 1220–1233):
  - `(1)` `tauQuotient_qwsNeg_one` and `tauCon_qwsNeg_toQuot_one`;
  - `(2)` `tauQuotient_qwsSup_eq_zero`, `tauQuotient_qwsInf_eq_zero`,
    `tauQuotient_qwsImp_eq_zero`, `tauCon_toQuot_qwsSup`, `tauCon_toQuot_qwsInf`, and
    `tauCon_toQuot_qwsImp`.
- Definition 4.6 & Proposition 4.7 (`\label{p0.3}`, `main.tex` lines 1235–1244):
  `tauQuotient_zero_eq_one` and `tauQuotient_isFlat`.
- Proposition 4.8 (`\label{CL7}`, `main.tex` lines 1246–1252):
  `subdirectEmbedHom_fst_surjective`, `subdirectEmbedHom_snd_surjective`, and
  `exists_wajsbergStar_prod_flat_embedding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081

open QuasiWajsbergStarAlgebra

/-! ### Direct Products and Projection Homomorphisms -/

section ProdAPI
variable {W V : Type*} [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V] (p q : W × V)

theorem prod_fst_qwsImp : (qwsImp p q).1 = qwsImp p.1 q.1 := rfl
theorem prod_snd_qwsImp : (qwsImp p q).2 = qwsImp p.2 q.2 := rfl
theorem prod_fst_qwsNeg : (qwsNeg p).1 = qwsNeg p.1 := rfl
theorem prod_snd_qwsNeg : (qwsNeg p).2 = qwsNeg p.2 := rfl
theorem prod_fst_qwsPos : (qwsPos p).1 = qwsPos p.1 := rfl
theorem prod_snd_qwsPos : (qwsPos p).2 = qwsPos p.2 := rfl
theorem prod_fst_qwsNegPart : (qwsNegPart p).1 = qwsNegPart p.1 := rfl
theorem prod_snd_qwsNegPart : (qwsNegPart p).2 = qwsNegPart p.2 := rfl
theorem prod_fst_qwsOne : (qwsOne : W × V).1 = qwsOne := rfl
theorem prod_snd_qwsOne : (qwsOne : W × V).2 = qwsOne := rfl
theorem prod_fst_qwsZero : (qwsZero : W × V).1 = qwsZero := rfl
theorem prod_snd_qwsZero : (qwsZero : W × V).2 = qwsZero := rfl
theorem prod_fst_qwsSup : (qwsSup p q).1 = qwsSup p.1 q.1 := rfl
theorem prod_snd_qwsSup : (qwsSup p q).2 = qwsSup p.2 q.2 := rfl
theorem prod_fst_qwsInf : (qwsInf p q).1 = qwsInf p.1 q.1 := rfl
theorem prod_snd_qwsInf : (qwsInf p q).2 = qwsInf p.2 q.2 := rfl

/-- Coordinatewise characterization of the natural quasi-order on `W × V`. -/
theorem prod_qwsLe_iff : qwsLe p q ↔ qwsLe p.1 q.1 ∧ qwsLe p.2 q.2 := by
  rw [qwsLe_def, qwsLe_def, qwsLe_def, Prod.ext_iff]
  rfl

/-- Coordinatewise characterization of regularity on `W × V`. -/
theorem prod_isRegular_iff : IsRegular p ↔ IsRegular p.1 ∧ IsRegular p.2 := by
  rw [isRegular_def, isRegular_def, isRegular_def, Prod.ext_iff]
  rfl

end ProdAPI

section PiAPI
variable {ι : Type*} {W : ι → Type*} [∀ i, QuasiWajsbergStarAlgebra (W i)]
  (f g : ∀ i, W i) (i : ι)

theorem pi_qwsImp_apply : qwsImp f g i = qwsImp (f i) (g i) := rfl
theorem pi_qwsNeg_apply : qwsNeg f i = qwsNeg (f i) := rfl
theorem pi_qwsPos_apply : qwsPos f i = qwsPos (f i) := rfl
theorem pi_qwsNegPart_apply : qwsNegPart f i = qwsNegPart (f i) := rfl
theorem pi_qwsOne_apply : (qwsOne : ∀ j, W j) i = qwsOne := rfl
theorem pi_qwsZero_apply : (qwsZero : ∀ j, W j) i = qwsZero := rfl
theorem pi_qwsSup_apply : qwsSup f g i = qwsSup (f i) (g i) := rfl
theorem pi_qwsInf_apply : qwsInf f g i = qwsInf (f i) (g i) := rfl

/-- Coordinatewise characterization of the natural quasi-order on `∀ i, W i`. -/
theorem pi_qwsLe_iff : qwsLe f g ↔ ∀ j, qwsLe (f j) (g j) := by
  simp only [qwsLe_def, funext_iff, pi_qwsSup_apply, pi_qwsImp_apply, pi_qwsZero_apply]

/-- Coordinatewise characterization of regularity on an indexed product `∀ i, W i`. -/
theorem pi_isRegular_iff : IsRegular f ↔ ∀ j, IsRegular (f j) := by
  simp only [isRegular_def, funext_iff, pi_qwsImp_apply, pi_qwsZero_apply]

end PiAPI

section ProductHoms

section BinaryProjections
variable (W V : Type*) [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V]

/-- First-coordinate projection homomorphism `W × V → W`. -/
def qwsFstHom : QuasiWajsbergStarHom (W × V) W :=
  ⟨Prod.fst, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Second-coordinate projection homomorphism `W × V → V`. -/
def qwsSndHom : QuasiWajsbergStarHom (W × V) V :=
  ⟨Prod.snd, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem qwsFstHom_def : ⇑(qwsFstHom W V) = Prod.fst := by rfl
theorem qwsSndHom_def : ⇑(qwsSndHom W V) = Prod.snd := by rfl

@[simp] theorem qwsFstHom_apply (p : W × V) : qwsFstHom W V p = p.1 := by rfl
@[simp] theorem qwsSndHom_apply (p : W × V) : qwsSndHom W V p = p.2 := by rfl

end BinaryProjections

section IndexedProjections
variable {ι W : Type*} {V : ι → Type*} [QuasiWajsbergStarAlgebra W]
  [∀ i, QuasiWajsbergStarAlgebra (V i)]

/-- Coordinate projection homomorphism `(∀ j, V j) → V i`. -/
def qwsProjHom (i : ι) : QuasiWajsbergStarHom (∀ j, V j) (V i) :=
  ⟨fun f ↦ f i, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem qwsProjHom_def (i : ι) : ⇑(qwsProjHom (V := V) i) = fun f ↦ f i := by rfl

@[simp] theorem qwsProjHom_apply (i : ι) (f : ∀ j, V j) : qwsProjHom i f = f i := by rfl

/-- Universal product homomorphism `W → ∀ i, V i` induced by a family `f : ∀ i, W → V i`. -/
def qwsPiHom (f : ∀ i, QuasiWajsbergStarHom W (V i)) : QuasiWajsbergStarHom W (∀ i, V i) where
  toFun x i := f i x
  map_qwsOne' := funext fun i ↦ (f i).map_qwsOne
  map_qwsNeg' x := funext fun i ↦ (f i).map_qwsNeg x
  map_qwsPos' x := funext fun i ↦ (f i).map_qwsPos x
  map_qwsNegPart' x := funext fun i ↦ (f i).map_qwsNegPart x
  map_qwsImp' x y := funext fun i ↦ (f i).map_qwsImp x y

theorem qwsPiHom_def (f : ∀ i, QuasiWajsbergStarHom W (V i)) :
    ⇑(qwsPiHom f) = fun x i ↦ f i x := by rfl

@[simp]
theorem qwsPiHom_apply (f : ∀ i, QuasiWajsbergStarHom W (V i)) (x : W) (i : ι) :
    qwsPiHom f x i = f i x := by rfl

end IndexedProjections

end ProductHoms

/-! ### Regular Set `R(W)` Memberships -/

section RegularSetMembership
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

/-- The top unit `1` belongs to `R(W)`. -/
theorem qwsOne_mem_regularSet : (qwsOne : W) ∈ regularSet W :=
  (mem_regularSet_iff qwsOne).mpr ((isRegular_def qwsOne).mpr qwsZero_imp_one)

/-- The neutral element `0` belongs to `R(W)`. -/
theorem qwsZero_mem_regularSet : (qwsZero : W) ∈ regularSet W :=
  (mem_regularSet_iff qwsZero).mpr ((isRegular_def qwsZero).mpr (qwsZero_eq_qwsImp_self _).symm)

/-- The bottom constant `¬1` belongs to `R(W)`. -/
theorem qwsNeg_qwsOne_mem_regularSet : qwsNeg (qwsOne : W) ∈ regularSet W :=
  (mem_regularSet_iff _).mpr ((isRegular_def _).mpr qwsZero_qwsImp_neg_one)

/-- Every implication `x → y` belongs to `R(W)`. -/
theorem qwsImp_mem_regularSet (x y : W) : qwsImp x y ∈ regularSet W :=
  (mem_regularSet_iff _).mpr ((isRegular_def _).mpr (qwsZero_imp_qwsImp x y))

/-- Every negated implication `¬(x → y)` belongs to `R(W)`. -/
theorem qwsNeg_qwsImp_mem_regularSet (x y : W) : qwsNeg (qwsImp x y) ∈ regularSet W :=
  (mem_regularSet_iff _).mpr ((isRegular_def _).mpr (qwsZero_qwsImp_neg_imp x y))

end RegularSetMembership

/-! ### Congruences `μ` and `τ`, Equivalence Classes, and Congruence Calculus -/

/-- For every quasi-Wajsberg* algebra `W`, there exists a unique congruence `μ` on `W` relating
`x` and `y` if and only if `x ≤ y` and `y ≤ x` (witnessed by `muCon W`). -/
theorem existsUnique_congruence_mu (W : Type*) [QuasiWajsbergStarAlgebra W] :
    ∃! c : QuasiWajsbergStarCon W, ∀ x y, c.r x y ↔ qwsLe x y ∧ qwsLe y x := by
  refine ⟨muCon W, fun x y ↦ muCon_def x y, fun c hc ↦ ?_⟩
  ext x y
  exact (hc x y).trans (muCon_def x y).symm

/-- For every quasi-Wajsberg* algebra `W`, there exists a unique congruence `τ` on `W` relating
`x` and `y` if and only if `x = y` or `x, y ∈ R(W)` (witnessed by `tauCon W`). -/
theorem existsUnique_congruence_tau (W : Type*) [QuasiWajsbergStarAlgebra W] :
    ∃! c : QuasiWajsbergStarCon W,
      ∀ x y, c.r x y ↔ x = y ∨ (x ∈ regularSet W ∧ y ∈ regularSet W) := by
  refine ⟨tauCon W, fun x y ↦ by simp only [tauCon_def, mem_regularSet_iff], fun c hc ↦ ?_⟩
  ext x y
  simp only [hc x y, tauCon_def, mem_regularSet_iff]

section EquivClass
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

/-- The equivalence class `x / c = {y ∈ W | ⟨x, y⟩ ∈ c}` of `x` modulo a congruence `c`. -/
def qwsEquivClass (c : QuasiWajsbergStarCon W) (x : W) : Set W :=
  {y : W | c.r x y}

theorem qwsEquivClass_def (c : QuasiWajsbergStarCon W) (x : W) :
    qwsEquivClass c x = {y : W | c.r x y} := by rfl

@[simp]
theorem mem_qwsEquivClass_iff (c : QuasiWajsbergStarCon W) (x y : W) :
    y ∈ qwsEquivClass c x ↔ c.r x y := by rfl

/-- Every element belongs to its own congruence class. -/
theorem self_mem_qwsEquivClass (c : QuasiWajsbergStarCon W) (x : W) :
    x ∈ qwsEquivClass c x := by
  exact c.refl x

/-- Two congruence classes `x / c` and `y / c` coincide if and only if `⟨x, y⟩ ∈ c`. -/
theorem qwsEquivClass_eq_iff (c : QuasiWajsbergStarCon W) (x y : W) :
    qwsEquivClass c x = qwsEquivClass c y ↔ c.r x y :=
  ⟨fun h ↦ (mem_qwsEquivClass_iff c x y).mp (h ▸ self_mem_qwsEquivClass c y),
    fun hxy ↦ Set.ext fun z ↦ by
      simp only [mem_qwsEquivClass_iff]
      exact ⟨fun hxz ↦ c.trans (c.symm hxy) hxz, fun hyz ↦ c.trans hxy hyz⟩⟩

/-- Regularization characterization of `μ`: `⟨x, y⟩ ∈ μ` if and only if `0 → x = 0 → y`. -/
theorem muCon_iff_qwsZero_imp_eq (x y : W) :
    (muCon W).r x y ↔ qwsImp qwsZero x = qwsImp qwsZero y :=
  muCon_iff_zero_imp_eq x y

end EquivClass

section MuTauCalculus
variable (W : Type*) [QuasiWajsbergStarAlgebra W]

/-- Set-of-pairs diagonal identity `μ ∩ τ = Δ` on `W × W`. -/
theorem muCon_inter_tauCon_eq_diagonal :
    {p : W × W | (muCon W).r p.1 p.2} ∩ {p : W × W | (tauCon W).r p.1 p.2} =
      {p : W × W | p.1 = p.2} :=
  Set.ext fun ⟨x, y⟩ ↦ muCon_inf_tauCon_iff x y

/-- Binary-relation diagonal identity `μ ∩ τ = Eq` on `W`. -/
theorem muCon_inf_tauCon_eq :
    (fun x y : W ↦ (muCon W).r x y ∧ (tauCon W).r x y) = Eq :=
  funext fun x ↦ funext fun y ↦ propext (muCon_inf_tauCon_iff x y)

/-- `k`-fold relational composition `θ₁ ∘ θ₂ ∘ ⋯ ∘ θₖ` with each factor `θᵢ ∈ {μ, τ}`
(with `k = 0` denoting the identity relation `Eq`). -/
def muTauChain : ℕ → W → W → Prop
  | 0, x, y => x = y
  | k + 1, x, y =>
      Relation.Comp (muTauChain k) (fun a b ↦ (muCon W).r a b ∨ (tauCon W).r a b) x y

@[simp]
theorem muTauChain_zero (x y : W) : muTauChain W 0 x y ↔ x = y := by rfl

@[simp]
theorem muTauChain_succ (k : ℕ) (x y : W) :
    muTauChain W (k + 1) x y ↔
      Relation.Comp (muTauChain W k) (fun a b ↦ (muCon W).r a b ∨ (tauCon W).r a b) x y := by
  rfl

/-- Single-step (`k = 1`) chain characterization: `muTauChain W 1 x y ↔ ⟨x, y⟩ ∈ μ ∪ τ`. -/
theorem muTauChain_one_iff (x y : W) :
    muTauChain W 1 x y ↔ (muCon W).r x y ∨ (tauCon W).r x y := by
  rw [muTauChain_succ]
  exact ⟨fun ⟨z, hxz, hzy⟩ ↦ (muTauChain_zero W x z).mp hxz ▸ hzy,
    fun h ↦ ⟨x, (muTauChain_zero W x x).mpr rfl, h⟩⟩

/-- The union `G(μ ∪ τ) = ⋃_{1 ≤ k < ∞} (θ₁ ∘ ⋯ ∘ θₖ)` of all nonempty finite relational
products of `μ` and `τ` on `W`. -/
def muTauGen (x y : W) : Prop :=
  ∃ k ≥ 1, muTauChain W k x y

theorem muTauGen_def (x y : W) : muTauGen W x y = (∃ k ≥ 1, muTauChain W k x y) := by rfl

@[simp]
theorem muTauGen_iff (x y : W) : muTauGen W x y ↔ ∃ k ≥ 1, muTauChain W k x y := by rfl

/-- Equivalence between the indexed finite-chain union `muTauGen W` and the transitive closure
`Relation.TransGen` of `μ ∪ τ`. -/
theorem muTauGen_iff_transGen (x y : W) :
    muTauGen W x y ↔ Relation.TransGen (fun a b ↦ (muCon W).r a b ∨ (tauCon W).r a b) x y := by
  rw [muTauGen_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hchain⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    induction n generalizing y with
    | zero => exact .single ((muTauChain_one_iff W x y).mp hchain)
    | succ m ih =>
      obtain ⟨z, hxz, hzy⟩ := (muTauChain_succ W (m + 1) x y).mp hchain
      exact (ih z (Nat.succ_le_succ (Nat.zero_le m)) hxz).tail hzy
  · intro h
    induction h with
    | single h1 => exact ⟨1, le_rfl, (muTauChain_one_iff W x _).mpr h1⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk, hchain⟩ := ih
      exact ⟨k + 1, Nat.le_add_right_of_le hk, (muTauChain_succ W k x _).mpr ⟨_, hchain, hstep⟩⟩

/-- Every pair `(x, y)` in `W` is connected by the 3-fold relational product `μ ∘ τ ∘ μ` via
`x ~_μ (0 → x) ~_τ (0 → y) ~_μ y`. -/
theorem comp_muCon_tauCon_muCon_eq_top (x y : W) :
    Relation.Comp (Relation.Comp (muCon W).r (tauCon W).r) (muCon W).r x y :=
  ⟨qwsImp qwsZero y,
    ⟨qwsImp qwsZero x,
      (muCon_iff_qwsZero_imp_eq x _).mpr (qwsZero_imp_qwsImp qwsZero x).symm,
      (tauCon_def _ _).mpr (Or.inr ⟨isRegular_qwsImp qwsZero x, isRegular_qwsImp qwsZero y⟩)⟩,
    (muCon_iff_qwsZero_imp_eq _ y).mpr (qwsZero_imp_qwsImp qwsZero y)⟩

/-- `G(μ ∪ τ) = ∇`: every pair `(x, y)` in `W` belongs to `muTauGen W`. -/
theorem muTauGen_eq_top (x y : W) : muTauGen W x y := by
  obtain ⟨z₂, ⟨z₁, h₁, h₂⟩, h₃⟩ := comp_muCon_tauCon_muCon_eq_top W x y
  rw [muTauGen_iff]
  refine ⟨3, by decide, ?_⟩
  simp only [muTauChain_succ]
  exact ⟨z₂, ⟨z₁, ⟨x, (muTauChain_zero W x x).mpr rfl, Or.inl h₁⟩, Or.inr h₂⟩, Or.inl h₃⟩

/-- Relational equality form of `G(μ ∪ τ) = ∇`. -/
theorem muTauGen_eq_universal : muTauGen W = fun _ _ ↦ True :=
  funext fun x ↦ funext fun y ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ muTauGen_eq_top W x y⟩

/-- Transitive-closure form of `G(μ ∪ τ) = ∇`: `Relation.TransGen (μ ∪ τ)` relates all pairs. -/
theorem transGen_muCon_or_tauCon_eq_top (x y : W) :
    Relation.TransGen (fun a b ↦ (muCon W).r a b ∨ (tauCon W).r a b) x y :=
  (muTauGen_iff_transGen W x y).mp (muTauGen_eq_top W x y)

variable {W} in
/-- Pointwise characterization: `(x / μ) ∩ (y / τ)` is nonempty iff `⟨x, y⟩ ∈ μ ∘ τ`. -/
theorem equivClass_muCon_inter_tauCon_nonempty_iff (x y : W) :
    (qwsEquivClass (muCon W) x ∩ qwsEquivClass (tauCon W) y).Nonempty ↔
      Relation.Comp (muCon W).r (tauCon W).r x y :=
  ⟨fun ⟨z, hxz, hyz⟩ ↦
      ⟨z, (mem_qwsEquivClass_iff _ _ _).mp hxz,
        (tauCon W).symm ((mem_qwsEquivClass_iff _ _ _).mp hyz)⟩,
    fun ⟨z, hxz, hzy⟩ ↦
      ⟨z, (mem_qwsEquivClass_iff _ _ _).mpr hxz,
        (mem_qwsEquivClass_iff _ _ _).mpr ((tauCon W).symm hzy)⟩⟩

/-- Global characterization: `μ ∘ τ = ∇` holds on `W` if and only if `(x / μ) ∩ (y / τ) ≠ ∅` for
all `x, y ∈ W`. -/
theorem comp_muCon_tauCon_eq_top_iff :
    (∀ x y : W, Relation.Comp (muCon W).r (tauCon W).r x y) ↔
      ∀ x y : W, (qwsEquivClass (muCon W) x ∩ qwsEquivClass (tauCon W) y).Nonempty :=
  forall₂_congr fun x y ↦ (equivClass_muCon_inter_tauCon_nonempty_iff x y).symm

/-- Structural characterization of two-step congruence permutability `μ ∘ τ = ∇`: on any
quasi-Wajsberg* algebra `W`, `μ ∘ τ = ∇` holds if and only if `W` is either regular or flat. -/
theorem comp_muCon_tauCon_eq_top_iff_regular_or_flat :
    (∀ x y : W, Relation.Comp (muCon W).r (tauCon W).r x y) ↔
      IsRegularAlgebra W ∨ IsFlat W := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hreg : IsRegularAlgebra W
    · exact Or.inl hreg
    · right
      rw [isRegularAlgebra_def] at hreg
      push Not at hreg
      obtain ⟨y, hy⟩ := hreg
      obtain ⟨z₀, hμ₀, hτ₀⟩ := h qwsZero y
      have hz₀ : z₀ = y :=
        ((tauCon_def z₀ y).mp hτ₀).elim _root_.id fun ⟨_, hy'⟩ ↦ (hy hy').elim
      obtain ⟨z₁, hμ₁, hτ₁⟩ := h qwsOne y
      have hz₁ : z₁ = y :=
        ((tauCon_def z₁ y).mp hτ₁).elim _root_.id fun ⟨_, hy'⟩ ↦ (hy hy').elim
      rw [hz₀, muCon_iff_qwsZero_imp_eq, qwsZero_qwsImp_qwsZero] at hμ₀
      rw [hz₁, muCon_iff_qwsZero_imp_eq, qwsZero_imp_one] at hμ₁
      exact isFlat_def.mpr (hμ₀.trans hμ₁.symm)
  · rintro (hreg | hflat) x y
    · rw [isRegularAlgebra_def] at hreg
      exact ⟨x, (muCon W).refl x, (tauCon_def x y).mpr (Or.inr ⟨hreg x, hreg y⟩)⟩
    · exact ⟨y, (muCon_iff_qwsZero_imp_eq x y).mpr
        ((qwsZero_qwsImp_eq_zero_of_isFlat hflat x).trans
          (qwsZero_qwsImp_eq_zero_of_isFlat hflat y).symm),
        (tauCon W).refl y⟩

end MuTauCalculus

/-- On `cartesianSquareQWS` (which is neither regular nor flat), `μ ∘ τ ≠ ∇`; in particular,
3-fold composition `μ ∘ τ ∘ μ` cannot be shortened globally to `μ ∘ τ`. -/
theorem not_comp_muCon_tauCon_eq_top_cartesianSquareQWS :
    ¬ ∀ x y : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Relation.Comp
        (@QuasiWajsbergStarCon.r _ cartesianSquareQWS (@muCon _ cartesianSquareQWS))
        (@QuasiWajsbergStarCon.r _ cartesianSquareQWS (@tauCon _ cartesianSquareQWS)) x y := by
  rw [@comp_muCon_tauCon_eq_top_iff_regular_or_flat _ cartesianSquareQWS]
  rintro (hreg | hflat)
  · exact not_isRegularAlgebra_cartesianSquareQWS hreg
  · exact not_isFlat_cartesianSquareQWS hflat

/-! ### Quotients `W / μ` and `W / τ` and Direct-Product Embedding -/

section QuotientAPI
variable {W : Type*} [QuasiWajsbergStarAlgebra W] (c : QuasiWajsbergStarCon W)

theorem toQuot_qwsOne : c.toQuot qwsOne = qwsOne := rfl

theorem toQuot_qwsZero : c.toQuot qwsZero = qwsZero := rfl

theorem qwsInf_toQuot (x y : W) :
    qwsInf (c.toQuot x) (c.toQuot y) = c.toQuot (qwsInf x y) := rfl

end QuotientAPI

section MuAndTauQuotients
variable (W : Type*) [QuasiWajsbergStarAlgebra W]

/-- In `W / μ`, left implication by `0` is the identity (`0 → q = q` for every `q ∈ W / μ`). -/
theorem isRegularAlgebra_muQuotient_eq (q : (muCon W).Quotient) :
    qwsImp qwsZero q = q :=
  _root_.Quotient.inductionOn q fun x ↦
    (muCon W).sound ((muCon_iff_qwsZero_imp_eq _ _).mpr (qwsZero_imp_qwsImp qwsZero x))

/-- The quotient `W / μ` carries a unique `WajsbergStarAlgebra` structure sharing the quotient
operations `wsImp = qwsImp`, `wsNeg = qwsNeg`, and `wsOne = qwsOne` (witnessed by
`muQuotientWajsbergStarAlgebra W`). -/
theorem existsUnique_wajsbergStarAlgebra_muQuotient :
    ∃! inst : WajsbergStarAlgebra (muCon W).Quotient,
      @WajsbergStarAlgebra.wsImp _ inst = qwsImp ∧
      @WajsbergStarAlgebra.wsNeg _ inst = qwsNeg ∧
      @WajsbergStarAlgebra.wsOne _ inst = qwsOne := by
  refine ⟨muQuotientWajsbergStarAlgebra W, ⟨rfl, rfl, rfl⟩, fun inst ⟨hImp, hNeg, hOne⟩ ↦ ?_⟩
  exact WajsbergStarAlgebra.ext_inst
    (fun x y ↦ congrFun (congrFun hImp x) y)
    (fun x ↦ congrFun hNeg x)
    hOne

/-- In `W / τ`, negation fixes the top element: `¬(1 / τ) = 1 / τ`. -/
theorem tauQuotient_qwsNeg_one : qwsNeg (qwsOne : (tauCon W).Quotient) = qwsOne :=
  (tauCon W).sound ((tauCon_def _ _).mpr
    (Or.inr ⟨(mem_regularSet_iff _).mp qwsNeg_qwsOne_mem_regularSet,
      (mem_regularSet_iff _).mp qwsOne_mem_regularSet⟩))

/-- Explicit quotient-projection form of `¬(1 / τ) = 1 / τ`. -/
theorem tauCon_qwsNeg_toQuot_one :
    qwsNeg ((tauCon W).toQuot qwsOne) = (tauCon W).toQuot qwsOne :=
  tauQuotient_qwsNeg_one W

variable {W} in
/-- Every join in `W / τ` collapses to `0 / τ`. -/
theorem tauQuotient_qwsSup_eq_zero (a b : (tauCon W).Quotient) : qwsSup a b = qwsZero :=
  _root_.Quotient.inductionOn₂ a b fun x y ↦
    (tauCon W).sound ((tauCon_def _ _).mpr
      (Or.inr ⟨(isRegular_def _).mpr (qwsZero_qwsImp_qwsSup x y),
        (mem_regularSet_iff _).mp qwsZero_mem_regularSet⟩))

variable {W} in
/-- Every meet in `W / τ` collapses to `0 / τ`. -/
theorem tauQuotient_qwsInf_eq_zero (a b : (tauCon W).Quotient) : qwsInf a b = qwsZero :=
  _root_.Quotient.inductionOn₂ a b fun x y ↦
    (tauCon W).sound ((tauCon_def _ _).mpr
      (Or.inr ⟨isRegular_qwsInf x y, (mem_regularSet_iff _).mp qwsZero_mem_regularSet⟩))

variable {W} in
/-- Every implication in `W / τ` collapses to `0 / τ`. -/
theorem tauQuotient_qwsImp_eq_zero (a b : (tauCon W).Quotient) : qwsImp a b = qwsZero :=
  _root_.Quotient.inductionOn₂ a b fun x y ↦
    (tauCon W).sound ((tauCon_def _ _).mpr
      (Or.inr ⟨(mem_regularSet_iff _).mp (qwsImp_mem_regularSet x y),
        (mem_regularSet_iff _).mp qwsZero_mem_regularSet⟩))

variable {W} in
/-- Explicit class form `(x / τ) ∨ (y / τ) = 0 / τ`. -/
theorem tauCon_toQuot_qwsSup (x y : W) :
    qwsSup ((tauCon W).toQuot x) ((tauCon W).toQuot y) = (tauCon W).toQuot qwsZero :=
  tauQuotient_qwsSup_eq_zero _ _

variable {W} in
/-- Explicit class form `(x / τ) ∧ (y / τ) = 0 / τ`. -/
theorem tauCon_toQuot_qwsInf (x y : W) :
    qwsInf ((tauCon W).toQuot x) ((tauCon W).toQuot y) = (tauCon W).toQuot qwsZero :=
  tauQuotient_qwsInf_eq_zero _ _

variable {W} in
/-- Explicit class form `(x / τ) → (y / τ) = 0 / τ`. -/
theorem tauCon_toQuot_qwsImp (x y : W) :
    qwsImp ((tauCon W).toQuot x) ((tauCon W).toQuot y) = (tauCon W).toQuot qwsZero :=
  tauQuotient_qwsImp_eq_zero _ _

/-- In `W / τ`, the neutral element `0 / τ` coincides with the unit `1 / τ`. -/
theorem tauQuotient_zero_eq_one : (qwsZero : (tauCon W).Quotient) = qwsOne :=
  (tauCon W).sound ((tauCon_def _ _).mpr
    (Or.inr ⟨(mem_regularSet_iff _).mp qwsZero_mem_regularSet,
      (mem_regularSet_iff _).mp qwsOne_mem_regularSet⟩))

/-- The quotient `W / τ` is a flat quasi-Wajsberg* algebra (`0 = 1`). -/
theorem tauQuotient_isFlat : QuasiWajsbergStarAlgebra.IsFlat (tauCon W).Quotient :=
  isFlat_def.mpr (tauQuotient_zero_eq_one W)

/-- First-coordinate surjectivity of `subdirectEmbedHom W : W → (W / μ) × (W / τ)`. -/
theorem subdirectEmbedHom_fst_surjective :
    Function.Surjective (fun x : W ↦ (subdirectEmbedHom W x).1) :=
  (muCon W).mkHom_surjective

/-- Second-coordinate surjectivity of `subdirectEmbedHom W : W → (W / μ) × (W / τ)`. -/
theorem subdirectEmbedHom_snd_surjective :
    Function.Surjective (fun x : W ↦ (subdirectEmbedHom W x).2) :=
  (tauCon W).mkHom_surjective

end MuAndTauQuotients

/-- Every quasi-Wajsberg* algebra `W` embeds into a direct product `M × F` of a Wajsberg*-algebra
`M` (`W / μ`) and a flat quasi-Wajsberg* algebra `F` (`W / τ`). -/
theorem exists_wajsbergStar_prod_flat_embedding.{u} (W : Type u) [QuasiWajsbergStarAlgebra W] :
    ∃ (M F : Type u) (_ : WajsbergStarAlgebra M) (_ : QuasiWajsbergStarAlgebra F),
      IsFlat F ∧
      ∃ f : QuasiWajsbergStarHom W (M × F), Function.Injective f := by
  let instM : WajsbergStarAlgebra (muCon W).Quotient := muQuotientWajsbergStarAlgebra W
  have hM : @WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra _ instM =
      (inferInstance : QuasiWajsbergStarAlgebra (muCon W).Quotient) :=
    toQuasiWajsbergStarAlgebra_toWajsbergStarAlgebraOfIsRegularAlgebra
      (isRegularAlgebra_muQuotient W)
  refine ⟨(muCon W).Quotient, (tauCon W).Quotient, instM, inferInstance, tauQuotient_isFlat W, ?_⟩
  rw [hM]
  exact ⟨subdirectEmbedHom W, subdirectEmbedHom_injective W⟩

end Papers.arxiv_2503_14081
