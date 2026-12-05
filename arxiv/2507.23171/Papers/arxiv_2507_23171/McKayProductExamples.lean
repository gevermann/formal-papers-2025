module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import PaperLib.RepresentationTheory.SU2.McKayCorrespondence
public import Papers.arxiv_2507_23171.DihedralCharacters
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.McKaySmallQuivers
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsFamilies
public import Papers.arxiv_2507_23171.SmallSubgroupsDihedral
public import Papers.arxiv_2507_23171.SmallSubgroupsTetrahedral
public import Papers.arxiv_2507_23171.TetrahedralCharacters

/-!
# McKay Quivers of Product Groups $\Gamma \times \mathbf{C}_m$

Formalizes Section 6.4 (`ssec:MQ.GxCm`, Proposition 6.1 `prop:MQ.GxCm`, Figures 5–11, and
Remark 6.2 `rem:MQ.Pk.Cm.RW`) of José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of
small finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

* **Cyclic generator quiver $Q_{\beta_1}(\mathbf{C}_m)$ (`\eqref{eq:Qb1.Cm}`, Figure 5)**:
  `CyclicOneVertex m`, `mckayMultiplicity_cyclicIrrep_one`, `cyclicOneMcKayQuiverEquiv`, and
  `fig5_cyclic_rho1_summary` (`m ∈ {5, 8, 9, 12}`).
* **Product quiver theorem (Proposition 6.1 `prop:MQ.GxCm`)**: `ShiftVertex Q m`,
  `mckayMultiplicity_externalTensor_cyclicIrrep_one`,
  `mcKayQuiver_externalTensor_cyclicIrrep_one_equiv`, and the `U(2)` natural-representation bridge
  connecting `u2NatRep G` directly to `ShiftVertex Q m`.
* **Six explicit product families (Figures 6–11)**: $\mathrm{B}\mathbf{D}_{2(4)} \times C_3$,
  $D_{8(3)} \times C_5$, $\mathrm{B}\mathbf{T} \times C_5$, $P'_{8\cdot 3^2} \times C_5$,
  $\mathrm{B}\mathbf{O} \times C_5$, and $\mathrm{B}\mathbf{I} \times C_7$, realized on the genuine
  `U(2)` subgroups from Section 4.
* **Remark 6.2 (`rem:MQ.Pk.Cm.RW`)**: `TetraShiftVertex k l`, universal CRT `Quiver.Equiv`
  (`tetraShiftEquiv`, `tetraShiftMcKayQuiverEquiv`) for all `k ≥ 1`, `l ≥ 1` with `Coprime l 3`,
  exact equivalence `paperTetraRelabelEquiv` for the paper's `i - j` renaming whenever
  `l ∣ 3^k + 1`, Figure 9 confirmation `rem_MQ_Pk_Cm_RW_fig9_valid` at `(k, l) = (2, 5)`, and
  counterexample `rem_MQ_Pk_Cm_RW_counterexample_k2_l7` at `(k, l) = (2, 7)`.

## Formalization notes
* In Remark 6.2 (`MQ-QuotSing.tex` lines 2134 and 2141), line 2141 prints `q = 3^k p + i` with
  the unbound variable `i` instead of `s`. Resolving `i` to `s` while keeping the `3^k`
  coefficient, the renaming `q = 3^k ((i - j) mod l) + i mod 3^k l` and
  `q = 3^k ((s - j) mod l) + s mod 3^(k-1) l` equals the CRT isomorphism (`paperTetraRelabelEquiv`)
  whenever `l ∣ 3^k + 1`, confirming Figure 9 at `(k, l) = (2, 5)` (`rem_MQ_Pk_Cm_RW_fig9_valid`),
  but fails when `l ∤ 3^k + 1` (e.g. `rem_MQ_Pk_Cm_RW_counterexample_k2_l7` at `k = 2, l = 7`).
  Pure Chinese remainder isomorphisms `ZMod (3^k * l) ≃+* ZMod (3^k) × ZMod l` and
  `ZMod (3^(k-1) * l) ≃+* ZMod (3^(k-1)) × ZMod l` give `\eqref{mq:P83k.Cm}` for all `k ≥ 1`,
  `l ≥ 1` with `Coprime l 3`.
-/

public section

namespace Papers.arxiv_2507_23171

open Multiplicative (ofAdd toAdd)
open TauCeti (AffineDynkinType DoubledQuiver irreducibleCharacters)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

private def qEquivTrans {A B C : Type*} [Quiver A] [Quiver B] [Quiver C]
    (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B C) : Quiver.Equiv A C where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv {a b} := e₁.homEquiv.trans (e₂.homEquiv (a := e₁.objEquiv a) (b := e₁.objEquiv b))

/-! ### Section 1: Cyclic Generator Quiver $Q_{\beta_1}(\mathbf{C}_m)$ and Figure 5 -/

section CyclicOneQuiver

/-- Vertex type $\beta_j$ ($j \in \mathbb{Z}/m\mathbb{Z}$) of the McKay quiver
$Q_{\beta_1}(\mathbf{C}_m)$, reusing `TauCeti.CyclicMcKayQuiver`. -/
abbrev CyclicOneVertex (m : ℕ) [NeZero m] : Type :=
  TauCeti.CyclicMcKayQuiver m (fun _ : Unit ↦ (1 : ZMod m))

private lemma zeta_pow_zmod_add_val (m : ℕ) [NeZero m] (l a b : ZMod m) :
    zeta m ^ (l.val * (a + b).val) = zeta m ^ (l.val * a.val) * zeta m ^ (l.val * b.val) := by
  have hmod (t : ℕ) : zeta m ^ (t % m) = zeta m ^ t := by
    conv_rhs => rw [← Nat.mod_add_div t m, pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
  symm
  rw [← pow_add, ← mul_add, ← hmod (l.val * (a.val + b.val)), ← Nat.mul_mod_mod, ← ZMod.val_add,
    hmod]

/-- Character identity $\chi_1 \cdot \chi_j = \chi_{j+1}$ in $\mathbf{C}_m$. -/
theorem cyclicIrrep_one_character_mul (m : ℕ) [NeZero m] (j : ZMod m)
    (g : Multiplicative (ZMod m)) :
    (cyclicIrrep m 1).character g * (cyclicIrrep m j).character g =
      (cyclicIrrep m (j + 1)).character g := by
  obtain ⟨l, rfl⟩ := Multiplicative.ofAdd.surjective g
  simp only [character_cyclicIrrep]
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) with rfl | hm
  · simp [Subsingleton.elim j 0, Subsingleton.elim l 0]
  · rw [← zeta_pow_zmod_add_val, add_comm 1 j]

/-- McKay multiplicity matrix $b_{jk} = \delta_{k, j+1}$ of $\mathbf{C}_m$ relative to
$\beta_1$ (`\eqref{eq:Qb1.Cm}`). -/
theorem mckayMultiplicity_cyclicIrrep_one (m : ℕ) [NeZero m] (j k : ZMod m) :
    (cyclicIrrep m 1).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv m j) (cyclicIrreducibleCharactersEquiv m k) =
      if k = j + 1 then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite (Multiplicative (ZMod m))
  refine Nat.cast_injective (R := ℂ) ?_
  rw [mckayMultiplicity_eq_charInner]
  have hmul : (fun g ↦ (cyclicIrrep m 1).character g *
      (cyclicIrreducibleCharactersEquiv m j).1 g) =
      (cyclicIrreducibleCharactersEquiv m (j + 1)).1 := by
    ext g
    simpa [cyclicIrreducibleCharactersEquiv_apply] using cyclicIrrep_one_character_mul m j g
  rw [hmul, charInner_irreducible_eq_ite]
  simp only [(cyclicIrreducibleCharactersEquiv m).injective.eq_iff]
  by_cases hjk : j + 1 = k
  · rw [ite_eq_left hjk, ite_eq_left hjk.symm]; norm_num
  · rw [ite_eq_right hjk, ite_eq_right (Ne.symm hjk)]; norm_num

/-- Explicit `Quiver.Equiv` between `McKayQuiver (cyclicIrrep m 1)` and `CyclicOneVertex m`. -/
noncomputable def cyclicOneMcKayQuiverEquiv (m : ℕ) [NeZero m] :
    Quiver.Equiv (Representation.McKayQuiver (cyclicIrrep m 1)) (CyclicOneVertex m) :=
  Representation.McKayQuiver.quiverEquivOfEquiv (cyclicIrrep m 1)
    ((TauCeti.CyclicMcKayQuiver.equivZMod m _).trans (cyclicIrreducibleCharactersEquiv m))
    fun u v ↦ by
      let _ : Fintype (u ⟶ v) := by dsimp [Quiver.Hom]; exact Subtype.fintype _
      have hcard : Fintype.card (u ⟶ v) =
          (cyclicIrrep m 1).mckayMultiplicity
            (cyclicIrreducibleCharactersEquiv m u.val)
            (cyclicIrreducibleCharactersEquiv m v.val) := by
        rw [← Nat.card_eq_fintype_card, mckayMultiplicity_cyclicIrrep_one]
        change Nat.card { _a : Unit // u.val + 1 = v.val } = _
        by_cases huv : v.val = u.val + 1
        · have e1 : { _a : Unit // u.val + 1 = v.val } ≃ Fin 1 :=
            ⟨fun _ ↦ 0, fun _ ↦ ⟨(), huv.symm⟩, fun ⟨(), _⟩ ↦ rfl, fun i ↦ Fin.ext (by omega)⟩
          rw [Nat.card_congr e1, Nat.card_fin]
          simp [huv]
        · have : IsEmpty { _a : Unit // u.val + 1 = v.val } := ⟨fun ⟨_, h⟩ ↦ huv h.symm⟩
          let _ : Fintype { _a : Unit // u.val + 1 = v.val } := Fintype.ofIsEmpty
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
          simp [huv]
      exact Fintype.equivFinOfCardEq hcard

/-- Figure 5 (`fig:MQCn.rho1`): McKay quivers $Q_{\beta_1}(\mathbf{C}_m)$ for
$m \in \{5, 8, 9, 12\}$. -/
theorem fig5_cyclic_rho1_summary :
    ∀ m ∈ ({5, 8, 9, 12} : Finset ℕ), ∃ (_ : NeZero m),
      Nat.card (CyclicOneVertex m) = m ∧
      Nonempty (Quiver.Equiv (Representation.McKayQuiver (cyclicIrrep m 1)) (CyclicOneVertex m)) ∧
      (∀ j k : ZMod m,
        (cyclicIrrep m 1).mckayMultiplicity
          (cyclicIrreducibleCharactersEquiv m j) (cyclicIrreducibleCharactersEquiv m k) =
          if k = j + 1 then 1 else 0) := by
  intro m hm
  have hm_pos : 0 < m := by fin_cases hm <;> decide
  have hne : NeZero m := ⟨hm_pos.ne'⟩
  refine ⟨hne, ?_, ⟨cyclicOneMcKayQuiverEquiv m⟩, mckayMultiplicity_cyclicIrrep_one m⟩
  rw [Nat.card_congr (TauCeti.CyclicMcKayQuiver.equivZMod m _), Nat.card_zmod]

end CyclicOneQuiver

/-! ### Section 2: Proposition 6.1 and the `U(2)` Natural-Representation Bridge -/

section ProductShift

/-- Vertices `(q, j)` of the product quiver $Q \otimes Q_{\beta_1}(\mathbf{C}_m)$ in
Proposition 6.1 (`prop:MQ.GxCm`). -/
@[ext] structure ShiftVertex (Q : Type*) (m : ℕ) : Type _ where
  /-- First coordinate vertex in `Q`. -/
  fst : Q
  /-- Second coordinate cyclic index $j \in \mathbb{Z}/m\mathbb{Z}$. -/
  snd : ZMod m
  deriving DecidableEq

/-- Product quiver structure on `ShiftVertex Q m`: from `(u, j)` to `(v, k)` there are
`Nat.card (u ⟶ v)` arrows if `k = j + 1`, and none otherwise. -/
instance instQuiverShiftVertex {Q : Type*} [Quiver.{0} Q] (m : ℕ) :
    Quiver.{0} (ShiftVertex Q m) where
  Hom u v := (u.fst ⟶ v.fst) × PLift (v.snd = u.snd + 1)

/-- Transport of `Quiver.Equiv` across `ShiftVertex · m`. -/
def ShiftVertex.quiverEquivMap {Q₁ Q₂ : Type*} [Quiver.{0} Q₁] [Quiver.{0} Q₂]
    (e : Quiver.Equiv Q₁ Q₂) (m : ℕ) : Quiver.Equiv (ShiftVertex Q₁ m) (ShiftVertex Q₂ m) where
  objEquiv :=
    { toFun := fun x ↦ ⟨e.objEquiv x.fst, x.snd⟩
      invFun := fun y ↦ ⟨e.objEquiv.symm y.fst, y.snd⟩
      left_inv := fun ⟨x, j⟩ ↦ by simp
      right_inv := fun ⟨y, j⟩ ↦ by simp }
  homEquiv {a b} := Equiv.prodCongr (e.homEquiv (a := a.fst) (b := b.fst)) (Equiv.refl _)

/-- Vertex cardinality of `ShiftVertex Q m` when `Q` is finite and `NeZero m`. -/
theorem natCard_shiftVertex (Q : Type*) (m : ℕ) :
    Nat.card (ShiftVertex Q m) = Nat.card Q * m := by
  have e : ShiftVertex Q m ≃ Q × ZMod m :=
    ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- **Proposition 6.1 (`prop:MQ.GxCm`) multiplicity formula**: for any finite group `G` with
representation `ρ` and irreducible character enumeration `eG`, the McKay multiplicity of
`ρ ⊠ β_1` from `(ψ_i, χ_k)` to `(ψ_j, χ_l)` is `a_{ij}` if `l = k + 1` and `0` otherwise. -/
theorem mckayMultiplicity_externalTensor_cyclicIrrep_one {G V ι : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (eG : ι ≃ irreducibleCharacters ℂ G)
    (m : ℕ) [NeZero m] (i j : ι) (k l : ZMod m) :
    (ρ.externalTensor (cyclicIrrep m 1)).mckayMultiplicity
        (prodIrreducibleCharactersEquiv eG (cyclicIrreducibleCharactersEquiv m) (i, k))
        (prodIrreducibleCharactersEquiv eG (cyclicIrreducibleCharactersEquiv m) (j, l)) =
      if l = k + 1 then ρ.mckayMultiplicity (eG i) (eG j) else 0 := by
  rw [mckayMultiplicity_externalTensor_prodEquiv, mckayMultiplicity_cyclicIrrep_one]
  split_ifs <;> simp

/-- **Proposition 6.1 (`prop:MQ.GxCm`)**: explicit `Quiver.Equiv` between
`McKayQuiver (ρ ⊠ β_1)` and `ShiftVertex (McKayQuiver ρ) m`. -/
noncomputable def mcKayQuiver_externalTensor_cyclicIrrep_one_equiv {G V : Type*} [Group G]
    [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (m : ℕ) [NeZero m] :
    Quiver.Equiv (Representation.McKayQuiver (ρ.externalTensor (cyclicIrrep m 1)))
      (ShiftVertex (Representation.McKayQuiver ρ) m) :=
  let eShift : ShiftVertex (Representation.McKayQuiver ρ) m ≃
      Representation.McKayQuiver ρ × ZMod m :=
    ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eVert : ShiftVertex (Representation.McKayQuiver ρ) m ≃
      irreducibleCharacters ℂ (G × Multiplicative (ZMod m)) :=
    eShift.trans (prodIrreducibleCharactersEquiv
      (Representation.McKayQuiver.equivIrreducibleCharacters ρ)
      (cyclicIrreducibleCharactersEquiv m))
  Representation.McKayQuiver.quiverEquivOfEquiv (ρ.externalTensor (cyclicIrrep m 1)) eVert
    fun u v ↦ by
      classical
      have hcard : Nat.card (u ⟶ v) =
          (ρ.externalTensor (cyclicIrrep m 1)).mckayMultiplicity (eVert u) (eVert v) := by
        change Nat.card ((u.fst ⟶ v.fst) × PLift (v.snd = u.snd + 1)) = _
        rw [Nat.card_prod, Representation.McKayQuiver.card_hom]
        change _ = (ρ.externalTensor (cyclicIrrep m 1)).mckayMultiplicity
          (prodIrreducibleCharactersEquiv
            (Representation.McKayQuiver.equivIrreducibleCharacters ρ)
            (cyclicIrreducibleCharactersEquiv m) (u.fst, u.snd))
          (prodIrreducibleCharactersEquiv
            (Representation.McKayQuiver.equivIrreducibleCharacters ρ)
            (cyclicIrreducibleCharactersEquiv m) (v.fst, v.snd))
        rw [mckayMultiplicity_externalTensor_cyclicIrrep_one]
        by_cases hvs : v.snd = u.snd + 1
        · have e1 : PLift (v.snd = u.snd + 1) ≃ Fin 1 :=
            ⟨fun _ ↦ 0, fun _ ↦ ⟨hvs⟩, fun _ ↦ rfl, fun i ↦ Fin.ext (by omega)⟩
          rw [Nat.card_congr e1, Nat.card_fin, mul_one, ite_eq_left hvs]
          simp [Representation.McKayQuiver.equivIrreducibleCharacters_apply]
        · have : IsEmpty (PLift (v.snd = u.snd + 1)) := ⟨fun p ↦ hvs p.down⟩
          let _ : Fintype (PLift (v.snd = u.snd + 1)) := Fintype.ofIsEmpty
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, mul_zero, ite_eq_right hvs]
      let _ : Fintype (u.fst ⟶ v.fst) := by
        rw [Representation.McKayQuiver.hom_def]; exact inferInstance
      have : Subsingleton (PLift (v.snd = u.snd + 1)) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
      let _ : Fintype (u ⟶ v) := Fintype.ofFinite ((u.fst ⟶ v.fst) × PLift (v.snd = u.snd + 1))
      exact Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)

/-- Transport `McKayQuiver (ρ ⊠ β_1)` to `ShiftVertex Q m` given `Quiver.Equiv (McKayQuiver ρ) Q`.
-/
noncomputable def mcKayQuiver_externalTensor_shiftEquiv {G V Q : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Quiver.{0} Q]
    (ρ : Representation ℂ G V) (m : ℕ) [NeZero m]
    (eQ : Quiver.Equiv (Representation.McKayQuiver ρ) Q) :
    Quiver.Equiv (Representation.McKayQuiver (ρ.externalTensor (cyclicIrrep m 1)))
      (ShiftVertex Q m) :=
  qEquivTrans (mcKayQuiver_externalTensor_cyclicIrrep_one_equiv ρ m)
    (ShiftVertex.quiverEquivMap eQ m)

/-- Generic bridge from a `U(2)` subgroup `G` equipped with an isomorphism `Γ × C_m ≃* G`
matching `ρ_Γ ⊠ β_1` at the character level to `ShiftVertex Q m`. -/
noncomputable def mcKayQuiver_u2NatRep_externalTensor_equiv
    {G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)} [Finite G]
    {Γ V Q : Type*} [Group Γ] [Finite Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Quiver.{0} Q] (ρΓ : Representation ℂ Γ V) (m : ℕ) [NeZero m]
    (eQ : Quiver.Equiv (Representation.McKayQuiver ρΓ) Q)
    (φ : Γ × Multiplicative (ZMod m) ≃* G)
    (hchar : Representation.character ((u2NatRep G).comp φ.toMonoidHom) =
      (ρΓ.externalTensor (cyclicIrrep m 1)).character) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep G)) (ShiftVertex Q m) :=
  have heq : Nonempty (Representation.Equiv ((u2NatRep G).comp φ.toMonoidHom)
      (ρΓ.externalTensor (cyclicIrrep m 1))) :=
    (character_eq_character_iff_equiv _ _).mpr hchar
  qEquivTrans
    (Representation.McKayQuiver.quiverEquivCompMulEquiv (u2NatRep G) φ).symm
    (qEquivTrans (Representation.McKayQuiver.quiverEquivOfRepEquiv heq.some)
      (mcKayQuiver_externalTensor_shiftEquiv ρΓ m eQ))

private lemma cyclicIrrep_one_character_eq_coe_circleGen (m : ℕ) [NeZero m] (hm : 0 < m)
    (k : Multiplicative (ZMod m)) :
    (circleGen m ^ k.toAdd.val : ℂ) = (cyclicIrrep m 1).character k := by
  have hk : k = Multiplicative.ofAdd k.toAdd := rfl
  rw [hk, character_cyclicIrrep, coe_circleGen_eq_zeta]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · simp [Subsingleton.elim k.toAdd 0]
  · have hv1 : (1 : ZMod m).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt hm2]
    rw [hv1, mul_one, toAdd_ofAdd]

private lemma character_u2NatRep_comp {G : Subgroup U2} {H : Type*} [Group H]
    (φ : H ≃* G) (x : H) :
    Representation.character ((u2NatRep G).comp φ.toMonoidHom) x = ((φ x : U2) : Mat2).trace := by
  have hlin : u2NatRep G (φ x) = Matrix.toLin' ((φ x : U2) : Mat2) :=
    LinearMap.ext (u2NatRep_apply G (φ x))
  change LinearMap.trace ℂ (Fin 2 → ℂ) (((u2NatRep G).comp φ.toMonoidHom) x) = _
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hlin, Matrix.trace_toLin'_eq]

private theorem character_u2ProdSubgroup_natRep (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (R : Subgroup TauCeti.SU2) (hneg : Matrix.su2NegOne ∈ R) :
    have : NeZero m := ⟨hm.ne'⟩
    Representation.character ((u2NatRep (u2ProdSubgroup m R)).comp
        (u2ProdSubgroup_mulEquiv m hm hodd R hneg).toMonoidHom) =
      ((su2NatRep R).externalTensor (cyclicIrrep m 1)).character := by
  have : NeZero m := ⟨hm.ne'⟩
  ext ⟨r, k⟩
  have hmat : ((u2ProdSubgroup_mulEquiv m hm hodd R hneg (r, k) : U2) : Mat2) =
      (circleGen m ^ k.toAdd.val : ℂ) • (r.1 : Mat2) := by
    rw [coe_u2ProdSubgroup_mulEquiv_apply, coe_u2CoverHom, Circle.coe_pow]
  rw [character_u2NatRep_comp, hmat, Matrix.trace_smul, smul_eq_mul,
    externalTensor_character_apply, character_su2NatRep,
    cyclicIrrep_one_character_eq_coe_circleGen m hm k, mul_comm]

/-- Generic product McKay quiver equivalence on `u2NatRep (u2ProdSubgroup m R)` whenever `R`
already has McKay quiver equivalence `eQ : Quiver.Equiv (McKayQuiver (su2NatRep R)) Q`. -/
noncomputable def u2ProdSubgroup_mcKayQuiverEquiv (m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (R : Subgroup TauCeti.SU2) [Finite R] (hneg : Matrix.su2NegOne ∈ R)
    {Q : Type*} [Quiver.{0} Q] (eQ : Quiver.Equiv (Representation.McKayQuiver (su2NatRep R)) Q) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (u2ProdSubgroup m R))) (ShiftVertex Q m) :=
  have : NeZero m := ⟨hm.ne'⟩
  mcKayQuiver_u2NatRep_externalTensor_equiv (su2NatRep R) m eQ
    (u2ProdSubgroup_mulEquiv m hm hodd R hneg)
    (character_u2ProdSubgroup_natRep m hm hodd R hneg)

private noncomputable def u2EqProdSubgroup_mcKayQuiverEquiv {G : Subgroup U2} [Finite G]
    (m : ℕ) (hm : 0 < m) (hodd : Odd m) (R : Subgroup TauCeti.SU2) [Finite R]
    (hneg : Matrix.su2NegOne ∈ R) (hG : G = u2ProdSubgroup m R)
    {Q : Type*} [Quiver.{0} Q] (eQ : Quiver.Equiv (Representation.McKayQuiver (su2NatRep R)) Q) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep G)) (ShiftVertex Q m) :=
  have : NeZero m := ⟨hm.ne'⟩
  let φ : R × Multiplicative (ZMod m) ≃* G :=
    (u2ProdSubgroup_mulEquiv m hm hodd R hneg).trans (MulEquiv.subgroupCongr hG.symm)
  mcKayQuiver_u2NatRep_externalTensor_equiv (su2NatRep R) m eQ φ (by
    ext ⟨r, k⟩
    have h1 : ((φ (r, k) : U2) : Mat2) =
        ((u2ProdSubgroup_mulEquiv m hm hodd R hneg (r, k) : U2) : Mat2) := rfl
    rw [character_u2NatRep_comp, h1, ← character_u2NatRep_comp]
    exact congrFun (character_u2ProdSubgroup_natRep m hm hodd R hneg) (r, k))

end ProductShift

/-! ### Section 3: Explicit Product Examples (`ssec:MQ.GxCm`, Figures 6–11) -/

section ProductExamples

/-- **Figure 6 (`sssec:D2(4)C3`, `fig:MQ.D2q.Cm`)**: $Q_{\rho_{\mathrm{NAT}}}
(\mathrm{B}\mathbf{D}_{2(4)} \times \mathbf{C}_3)$ for $\mathbb{D}_{7,4} \cong
\mathrm{B}\mathbf{D}_8 \times \mathbf{C}_3$ has group order $48$, $21$ vertices, and explicit
quiver equivalence to `ShiftVertex (DoubledQuiver (AffineDynkinType.D 6).graph) 3`. -/
theorem example_BD8_C3_quiver :
    Nat.card (smallDihedralProdU2 4 3) = 48 ∧
    Nat.card (ShiftVertex (DoubledQuiver (AffineDynkinType.D 6).graph) 3) = 21 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralProdU2 4 3)))
      (ShiftVertex (DoubledQuiver (AffineDynkinType.D 6).graph) 3)) := by
  have heq := smallDihedralProdU2_card_and_equiv 4 3 (by decide)
  have : Finite (smallDihedralProdU2 4 3) := Finite.of_equiv _ heq.2.some.toEquiv
  have eQ := u2EqProdSubgroup_mcKayQuiverEquiv 3 (by decide) (by decide)
    (TauCeti.SU2.binaryDihedralSubgroup 4) (su2NegOne_mem_binaryDihedral 4)
    (smallDihedralProdU2_def 4 3) (binaryDihedralMcKayQuiverEquiv 4 (by decide))
  refine ⟨heq.1, ?_, ⟨eQ⟩⟩
  rw [natCard_shiftVertex, Nat.card_congr
    (DoubledQuiver.vertexEquiv (AffineDynkinType.D 6).graph).symm, Nat.card_fin]
  decide

/-- Product McKay quiver equivalence for the twisted dihedral `U(2)` family
`smallDihedralTwistedU2 k r l` (`3 ≤ k`, `1 ≤ r`, `Odd l`). -/
noncomputable def smallDihedralTwisted_mcKayQuiverEquiv (k r l : ℕ) (hk : 3 ≤ k)
    (hr : 1 ≤ r) (hodd : Odd l) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralTwistedU2 k r l)))
      (ShiftVertex (DihedralSmallVertex k r) l) := by
  have hl_pos : 0 < l := hodd.pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  have hrange : (smallDihedralTwistedHom k r l hk).range = smallDihedralTwistedU2 k r l := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl_pos) with rfl | hl1
    · exact range_smallDihedralTwistedHom_one k r hk
    · exact range_smallDihedralTwistedHom k r l hk hl1
  have hcard_eq := smallDihedralTwistedU2_card_and_equiv k r l hk hodd
  have : Finite (DihedralPresented k r) :=
    Nat.finite_of_card_ne_zero (by rw [card_dihedralPresented k r (by omega)]; positivity)
  have : Finite (smallDihedralTwistedU2 k r l) := Finite.of_equiv _ hcard_eq.2.some.toEquiv
  let _ := Fintype.ofFinite (DihedralPresented k r × Multiplicative (ZMod l))
  let _ := Fintype.ofFinite (smallDihedralTwistedU2 k r l)
  have hcard_range : Fintype.card (DihedralPresented k r × Multiplicative (ZMod l)) =
      Fintype.card (smallDihedralTwistedHom k r l hk).range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hrange, hcard_eq.1,
      Nat.card_prod, card_dihedralPresented k r (by omega), Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  let φ : DihedralPresented k r × Multiplicative (ZMod l) ≃* smallDihedralTwistedU2 k r l :=
    (MulEquiv.ofBijective (smallDihedralTwistedHom k r l hk).rangeRestrict
      ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨(smallDihedralTwistedHom k r l hk).rangeRestrict_surjective, hcard_range⟩)).trans
      (MulEquiv.subgroupCongr hrange)
  refine mcKayQuiver_u2NatRep_externalTensor_equiv (dihedralRho k r (by omega) 1 1) l
    (dihedralNatRepMcKayQuiverEquiv k r (by omega) hr) φ ?_
  ext ⟨g, c⟩
  have hmat : ((φ (g, c) : U2) : Mat2) =
      (circleGen l ^ c.toAdd.val : ℂ) • (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) := by
    change ((smallDihedralTwistedHom k r l hk (g, c) : U2) : Mat2) = _
    rw [smallDihedralTwistedHom_apply, Submonoid.coe_mul, coe_u2CoverHom, OneMemClass.coe_one,
      Matrix.mul_smul, Matrix.mul_one, Circle.coe_pow]
  rw [character_u2NatRep_comp, hmat, Matrix.trace_smul, smul_eq_mul,
    externalTensor_character_apply, cyclicIrrep_one_character_eq_coe_circleGen l hl_pos c,
    mul_comm]
  congr 1
  have hlin : dihedralRho k r (by omega) 1 1 g =
      Matrix.toLin' (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) :=
    LinearMap.ext (dihedralRho_apply k r (by omega) 1 1 g)
  change _ = LinearMap.trace ℂ (Fin 2 → ℂ) (dihedralRho k r (by omega) 1 1 g)
  rw [hlin, Matrix.trace_toLin'_eq]

/-- **Figure 7 (`fig:MQ.D2k2r.Cm`)**: $Q_{\rho_{\mathrm{NAT}}}(D_{8(3)} \times \mathbf{C}_5)$
for $\mathbb{D}_{13,3} \cong D_{8(3)} \times \mathbf{C}_5$ has group order $120$, $60$ vertices
($40$ one-dimensional and $20$ two-dimensional), and explicit quiver equivalence to
`ShiftVertex (DihedralSmallVertex 3 1) 5`. -/
theorem example_D8_3_C5_quiver :
    Nat.card (smallDihedralTwistedU2 3 1 5) = 120 ∧
    Nat.card (ShiftVertex (DihedralSmallVertex 3 1) 5) = 60 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralTwistedU2 3 1 5)))
      (ShiftVertex (DihedralSmallVertex 3 1) 5)) := by
  have heq := smallDihedralTwistedU2_card_and_equiv 3 1 5 (by decide) (by decide)
  refine ⟨by simpa using heq.1, ?_, ⟨smallDihedralTwisted_mcKayQuiverEquiv 3 1 5
    (by decide) (by decide) (by decide)⟩⟩
  rw [natCard_shiftVertex, Nat.card_congr (dihedralSmallVertexEquivSum 3 1)]
  simp

/-- **Figure 8 (`sssec:BTC5`, `fig:MQ.BT.C5`)**: $Q_{\rho_{\mathrm{NAT}}}(\mathrm{B}\mathbf{T}
\times \mathbf{C}_5)$ for $\mathbb{T}_5 \cong \mathrm{B}\mathbf{T} \times \mathbf{C}_5$ has
group order $120$, $35$ vertices, and explicit quiver equivalence to
`ShiftVertex (DoubledQuiver AffineDynkinType.E6.graph) 5`. -/
theorem example_BT_C5_quiver :
    Nat.card (smallTetrahedralProdU2 5) = 120 ∧
    Nat.card (ShiftVertex (DoubledQuiver AffineDynkinType.E6.graph) 5) = 35 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralProdU2 5)))
      (ShiftVertex (DoubledQuiver AffineDynkinType.E6.graph) 5)) := by
  have heq := smallTetrahedralProdU2_card_and_equiv 5 (by decide)
  have : Finite (smallTetrahedralProdU2 5) := Finite.of_equiv _ heq.2.some.toEquiv
  have eQ := u2EqProdSubgroup_mcKayQuiverEquiv 5 (by decide) (by decide)
    binaryTetrahedralSU2
    (binaryTetrahedralSU2_def ▸
      su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryTetrahedralSubgroup)
    (smallTetrahedralProdU2_def 5 |>.trans (by rw [binaryTetrahedralSU2_def]))
    binaryTetrahedralMcKayQuiverEquiv
  refine ⟨by simpa using heq.1, ?_, ⟨eQ⟩⟩
  rw [natCard_shiftVertex,
    Nat.card_congr (DoubledQuiver.vertexEquiv AffineDynkinType.E6.graph).symm, Nat.card_fin]
  decide

/-- Product McKay quiver equivalence for the twisted tetrahedral `U(2)` family
`smallTetrahedralTwistedU2 k l` (`2 ≤ k`, `Odd l`, `Coprime l 3`). -/
noncomputable def smallTetrahedralTwisted_mcKayQuiverEquiv (k l : ℕ) (hk : 2 ≤ k)
    (hodd : Odd l) (hcop : Nat.Coprime l 3) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralTwistedU2 k l)))
      (ShiftVertex (TetraSmallVertex k) l) := by
  have hl_pos : 0 < l := hodd.pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  have hrange := range_smallTetrahedralTwistedHom k l hk hl_pos
  have hcard_eq := smallTetrahedralTwistedU2_card_and_equiv k l hk hodd hcop
  have : Finite (TetraPresented k) :=
    Nat.finite_of_card_ne_zero (by rw [card_tetraPresented k (by omega)]; positivity)
  have : Finite (smallTetrahedralTwistedU2 k l) := Finite.of_equiv _ hcard_eq.2.some.toEquiv
  let _ := Fintype.ofFinite (TetraPresented k × Multiplicative (ZMod l))
  let _ := Fintype.ofFinite (smallTetrahedralTwistedU2 k l)
  have hcard_range : Fintype.card (TetraPresented k × Multiplicative (ZMod l)) =
      Fintype.card (smallTetrahedralTwistedHom k l hk).range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hrange, hcard_eq.1,
      Nat.card_prod, card_tetraPresented k (by omega), Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  let φ : TetraPresented k × Multiplicative (ZMod l) ≃* smallTetrahedralTwistedU2 k l :=
    (MulEquiv.ofBijective (smallTetrahedralTwistedHom k l hk).rangeRestrict
      ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨(smallTetrahedralTwistedHom k l hk).rangeRestrict_surjective, hcard_range⟩)).trans
      (MulEquiv.subgroupCongr hrange)
  refine mcKayQuiver_u2NatRep_externalTensor_equiv (tetraRho k (by omega) 1) l
    (tetraNatRepMcKayQuiverEquiv k (by omega)) φ ?_
  have hunit := Representation.char_iso (tetraUnitaryRho_equiv_tetraRho k (by omega)).some
  ext ⟨g, c⟩
  have hmat : ((φ (g, c) : U2) : Mat2) =
      (circleGen l ^ c.toAdd.val : ℂ) • (tetraUnitaryRhoHom k (by omega) g : Mat2) := by
    change ((smallTetrahedralTwistedHom k l hk (g, c) : U2) : Mat2) = _
    rw [smallTetrahedralTwistedHom_apply, Submonoid.coe_mul, coe_u2CoverHom, OneMemClass.coe_one,
      Matrix.mul_smul, Matrix.mul_one, Circle.coe_pow]
  rw [character_u2NatRep_comp, hmat, Matrix.trace_smul, smul_eq_mul,
    externalTensor_character_apply, cyclicIrrep_one_character_eq_coe_circleGen l hl_pos c,
    mul_comm, ← congrFun hunit g]
  congr 1
  have hlin : tetraUnitaryRhoRep k (by omega) g =
      Matrix.toLin' (tetraUnitaryRhoHom k (by omega) g : Mat2) :=
    LinearMap.ext (tetraUnitaryRhoRep_apply k (by omega) g)
  change _ = LinearMap.trace ℂ (Fin 2 → ℂ) (tetraUnitaryRhoRep k (by omega) g)
  rw [hlin, Matrix.trace_toLin'_eq]

/-- **Figure 9 (`fig:MQ.Pk.Cm`)**: $Q_{\rho_{\mathrm{NAT}}}(P'_{8\cdot 3^2} \times \mathbf{C}_5)$
for $\mathbb{T}_{15} \cong P'_{8\cdot 3^2} \times \mathbf{C}_5$ has group order $360$, $105$
vertices ($45$ one-dimensional, $45$ two-dimensional, $15$ three-dimensional), and explicit quiver
equivalence to `ShiftVertex (TetraSmallVertex 2) 5`. -/
theorem example_P72_C5_quiver :
    Nat.card (smallTetrahedralTwistedU2 2 5) = 360 ∧
    Nat.card (ShiftVertex (TetraSmallVertex 2) 5) = 105 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralTwistedU2 2 5)))
      (ShiftVertex (TetraSmallVertex 2) 5)) := by
  have heq := smallTetrahedralTwistedU2_card_and_equiv 2 5 (by decide) (by decide) (by decide)
  refine ⟨by simpa using heq.1, ?_, ⟨smallTetrahedralTwisted_mcKayQuiverEquiv 2 5
    (by decide) (by decide) (by decide)⟩⟩
  rw [natCard_shiftVertex, Nat.card_congr (tetraSmallVertexEquivSum 2)]
  simp

/-- **Figure 10 (`sssec:BOC5`, `fig:MQ.BO.C5`)**: $Q_{\rho_{\mathrm{NAT}}}(\mathrm{B}\mathbf{O}
\times \mathbf{C}_5)$ for $\mathbb{O}_5 \cong \mathrm{B}\mathbf{O} \times \mathbf{C}_5$ has
group order $240$, $40$ vertices, and explicit quiver equivalence to
`ShiftVertex (DoubledQuiver AffineDynkinType.E7.graph) 5`. -/
theorem example_BO_C5_quiver :
    Nat.card (smallOctahedralU2 5) = 240 ∧
    Nat.card (ShiftVertex (DoubledQuiver AffineDynkinType.E7.graph) 5) = 40 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallOctahedralU2 5)))
      (ShiftVertex (DoubledQuiver AffineDynkinType.E7.graph) 5)) := by
  have heq := smallOctahedralU2_card_and_equiv 5 (by decide)
  have : Finite (smallOctahedralU2 5) := Finite.of_equiv _ heq.2.some.toEquiv
  have eQ := u2EqProdSubgroup_mcKayQuiverEquiv 5 (by decide) (by decide)
    binaryOctahedralSU2
    (binaryOctahedralSU2_def ▸
      su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryOctahedralSubgroup)
    (smallOctahedralU2_def 5 |>.trans (by rw [binaryOctahedralSU2_def]))
    binaryOctahedralMcKayQuiverEquiv
  refine ⟨by simpa using heq.1, ?_, ⟨eQ⟩⟩
  rw [natCard_shiftVertex,
    Nat.card_congr (DoubledQuiver.vertexEquiv AffineDynkinType.E7.graph).symm, Nat.card_fin]
  decide

/-- **Figure 11 (`sssec:BIC7`, `fig:MQ.BI.C7`)**: $Q_{\rho_{\mathrm{NAT}}}(\mathrm{B}\mathbf{I}
\times \mathbf{C}_7)$ for $\mathbb{I}_7 \cong \mathrm{B}\mathbf{I} \times \mathbf{C}_7$ has
group order $840$, $63$ vertices, and explicit quiver equivalence to
`ShiftVertex (DoubledQuiver AffineDynkinType.E8.graph) 7`. -/
theorem example_BI_C7_quiver :
    Nat.card (smallIcosahedralU2 7) = 840 ∧
    Nat.card (ShiftVertex (DoubledQuiver AffineDynkinType.E8.graph) 7) = 63 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallIcosahedralU2 7)))
      (ShiftVertex (DoubledQuiver AffineDynkinType.E8.graph) 7)) := by
  have heq := smallIcosahedralU2_card_and_equiv 7 (by decide)
  have : Finite (smallIcosahedralU2 7) := Finite.of_equiv _ heq.2.some.toEquiv
  have eQ := u2EqProdSubgroup_mcKayQuiverEquiv 7 (by decide) (by decide)
    binaryIcosahedralSU2
    (binaryIcosahedralSU2_def ▸
      su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryIcosahedralSubgroup)
    (smallIcosahedralU2_def 7 |>.trans (by rw [binaryIcosahedralSU2_def]))
    binaryIcosahedralMcKayQuiverEquiv
  refine ⟨by simpa using heq.1, ?_, ⟨eQ⟩⟩
  rw [natCard_shiftVertex,
    Nat.card_congr (DoubledQuiver.vertexEquiv AffineDynkinType.E8.graph).symm, Nat.card_fin]
  decide

end ProductExamples

/-! ### Section 4: Remark 6.2 (`rem:MQ.Pk.Cm.RW`), Universal CRT Quiver, and Discrepancy -/

section Remark62TetraShift

/-- Relabeled vertex set `\tilde{\alpha}_q`, `\tilde{\varrho}_q` (`q ∈ ZMod (3^k * l)`), and
`\tilde{\varsigma}_q` (`q ∈ ZMod (3^(k-1) * l)`) of Remark 6.2 (`\eqref{mq:P83k.Cm}`). -/
inductive TetraShiftVertex (k l : ℕ) : Type
  | oneDim (q : ZMod (3 ^ k * l))
  | twoDim (q : ZMod (3 ^ k * l))
  | threeDim (q : ZMod (3 ^ (k - 1) * l))
  deriving DecidableEq

/-- Canonical equivalence from `TetraShiftVertex k l` to
`ZMod (3 ^ k * l) ⊕ ZMod (3 ^ k * l) ⊕ ZMod (3 ^ (k - 1) * l)`. -/
def tetraShiftVertexEquivSum (k l : ℕ) :
    TetraShiftVertex k l ≃ ZMod (3 ^ k * l) ⊕ ZMod (3 ^ k * l) ⊕ ZMod (3 ^ (k - 1) * l) where
  toFun
    | .oneDim q => .inl q
    | .twoDim q => .inr (.inl q)
    | .threeDim q => .inr (.inr q)
  invFun
    | .inl q => .oneDim q
    | .inr (.inl q) => .twoDim q
    | .inr (.inr q) => .threeDim q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- Explicit adjacency predicate for `\eqref{mq:P83k.Cm}` in Remark 6.2. -/
@[expose] def tetraShiftAdj (k l : ℕ) (u v : TetraShiftVertex k l) : Prop :=
  match u with
  | .oneDim q => v = .twoDim (q + 1)
  | .twoDim q => v = .oneDim (q + 1) ∨ v = .threeDim (ZMod.cast (q + 1))
  | .threeDim q =>
    v = .twoDim ((q.val + 1 : ℕ) : ZMod (3 ^ k * l)) ∨
    v = .twoDim ((3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l)) ∨
    v = .twoDim ((2 * 3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l))

theorem tetraShiftAdj_oneDim (k l : ℕ) (q : ZMod (3 ^ k * l)) (v : TetraShiftVertex k l) :
    tetraShiftAdj k l (.oneDim q) v ↔ v = .twoDim (q + 1) := Iff.rfl

theorem tetraShiftAdj_twoDim (k l : ℕ) (q : ZMod (3 ^ k * l)) (v : TetraShiftVertex k l) :
    tetraShiftAdj k l (.twoDim q) v ↔
      v = .oneDim (q + 1) ∨ v = .threeDim (ZMod.cast (q + 1)) := Iff.rfl

theorem tetraShiftAdj_threeDim (k l : ℕ) (q : ZMod (3 ^ (k - 1) * l)) (v : TetraShiftVertex k l) :
    tetraShiftAdj k l (.threeDim q) v ↔
      v = .twoDim ((q.val + 1 : ℕ) : ZMod (3 ^ k * l)) ∨
      v = .twoDim ((3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l)) ∨
      v = .twoDim ((2 * 3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l)) := Iff.rfl

instance instDecidableTetraShiftAdj (k l : ℕ) (u v : TetraShiftVertex k l) :
    Decidable (tetraShiftAdj k l u v) := by
  cases u <;> simp only [tetraShiftAdj] <;> infer_instance

/-- Directed quiver structure on `TetraShiftVertex k l` with simple edges given by
`tetraShiftAdj`. -/
instance instQuiverTetraShiftVertex (k l : ℕ) : Quiver.{0} (TetraShiftVertex k l) where
  Hom u v := Fin (if tetraShiftAdj k l u v then 1 else 0)

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma finEquivZMod_apply (n : ℕ) [NeZero n] (i : Fin n) :
    finEquivZMod n i = (i : ZMod n) := rfl

private lemma finEquivZMod_mod_succ (n : ℕ) [NeZero n] (i : Fin n) :
    finEquivZMod n ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ =
      finEquivZMod n i + 1 := by
  rw [finEquivZMod_apply, finEquivZMod_apply]
  change (((i.val + 1) % n : ℕ) : ZMod n) = (i.val : ZMod n) + 1
  have hm : ((i.val + 1 : ℕ) : ZMod n) = (((i.val + 1) % n : ℕ) : ZMod n) := by
    conv_lhs => rw [← Nat.mod_add_div (i.val + 1) n]
    push_cast; simp
  rw [← hm]; push_cast; rfl

private lemma chineseRemainder_fst {a b : ℕ} (h : Nat.Coprime a b) (x : ZMod (a * b)) :
    (ZMod.chineseRemainder h x).1 = ZMod.cast x := by
  simp [ZMod.chineseRemainder]

private lemma chineseRemainder_snd {a b : ℕ} (h : Nat.Coprime a b) (x : ZMod (a * b)) :
    (ZMod.chineseRemainder h x).2 = ZMod.cast x := by
  simp [ZMod.chineseRemainder]

private lemma cast_zmod_cast_left {a b c : ℕ} [NeZero c] (hab : a ∣ b) (hbc : b ∣ c)
    (q : ZMod c) :
    (ZMod.cast (ZMod.cast q : ZMod b) : ZMod a) = ZMod.cast q := by
  have hq : (ZMod.cast q : ZMod b) = (q.val : ZMod b) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val q, ZMod.cast_natCast hbc]
  rw [hq, ZMod.cast_natCast hab, ← ZMod.cast_natCast (hab.trans hbc), ZMod.natCast_zmod_val]

private lemma cast_three_pow_mul_zmod {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (q : ZMod (3 ^ k * l)) :
    have : NeZero (3 ^ (k - 1) * l) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)⟩
    have : NeZero l := ⟨by omega⟩
    (ZMod.cast (ZMod.cast q : ZMod (3 ^ (k - 1) * l)) : ZMod (3 ^ (k - 1))) =
      ZMod.cast (ZMod.cast q : ZMod (3 ^ k)) ∧
    (ZMod.cast (ZMod.cast q : ZMod (3 ^ (k - 1) * l)) : ZMod l) =
      ZMod.cast q := by
  have : NeZero (3 ^ (k - 1) * l) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)⟩
  have : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (3 ^ k * l) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)⟩
  have hdvd1 : 3 ^ (k - 1) * l ∣ 3 ^ k * l :=
    ⟨3, by
      calc 3 ^ k * l = (3 * 3 ^ (k - 1)) * l := by rw [← pow_succ', Nat.sub_add_cancel hk]
        _ = 3 ^ (k - 1) * l * 3 := by ring⟩
  have hdvd2 : 3 ^ (k - 1) ∣ 3 ^ k := pow_dvd_pow 3 (by omega)
  refine ⟨?_, ?_⟩
  · rw [cast_zmod_cast_left ⟨l, rfl⟩ hdvd1 q, cast_zmod_cast_left hdvd2 ⟨l, rfl⟩ q]
  · rw [cast_zmod_cast_left ⟨3 ^ (k - 1), mul_comm _ _⟩ hdvd1 q]

private def tetraShiftObjFun (k l : ℕ) [NeZero (3 ^ k)] [NeZero (3 ^ (k - 1))]
    (e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l)
    (e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l) :
    ShiftVertex (TetraSmallVertex k) l → TetraShiftVertex k l
  | ⟨.oneDim i, j⟩ => .oneDim (e3k.symm (finEquivZMod (3 ^ k) i, j))
  | ⟨.twoDim i, j⟩ => .twoDim (e3k.symm (finEquivZMod (3 ^ k) i, j))
  | ⟨.threeDim s, j⟩ => .threeDim (e3km1.symm (finEquivZMod (3 ^ (k - 1)) s, j))

private def tetraShiftObjInv (k l : ℕ) [NeZero (3 ^ k)] [NeZero (3 ^ (k - 1))]
    (e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l)
    (e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l) :
    TetraShiftVertex k l → ShiftVertex (TetraSmallVertex k) l
  | .oneDim q => ⟨.oneDim ((finEquivZMod (3 ^ k)).symm (e3k q).1), (e3k q).2⟩
  | .twoDim q => ⟨.twoDim ((finEquivZMod (3 ^ k)).symm (e3k q).1), (e3k q).2⟩
  | .threeDim q => ⟨.threeDim ((finEquivZMod (3 ^ (k - 1))).symm (e3km1 q).1), (e3km1 q).2⟩

private lemma tetraShiftObjFun_oneDim (k l : ℕ) [NeZero (3 ^ k)] [NeZero (3 ^ (k - 1))]
    (e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l)
    (e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l)
    (i : Fin (3 ^ k)) (j : ZMod l) :
    tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i, j⟩ =
      .oneDim (e3k.symm (finEquivZMod (3 ^ k) i, j)) := rfl

private lemma tetraShiftObjFun_twoDim (k l : ℕ) [NeZero (3 ^ k)] [NeZero (3 ^ (k - 1))]
    (e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l)
    (e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l)
    (i : Fin (3 ^ k)) (j : ZMod l) :
    tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i, j⟩ =
      .twoDim (e3k.symm (finEquivZMod (3 ^ k) i, j)) := rfl

private lemma tetraShiftObjFun_threeDim (k l : ℕ) [NeZero (3 ^ k)] [NeZero (3 ^ (k - 1))]
    (e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l)
    (e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l)
    (s : Fin (3 ^ (k - 1))) (j : ZMod l) :
    tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s, j⟩ =
      .threeDim (e3km1.symm (finEquivZMod (3 ^ (k - 1)) s, j)) := rfl

/-- **Universal Remark 6.2 (`rem:MQ.Pk.Cm.RW`) isomorphism via CRT**: for every `k ≥ 1`,
`l ≥ 1` with `Nat.Coprime l 3`, the product quiver `ShiftVertex (TetraSmallVertex k) l` is
isomorphic to `TetraShiftVertex k l` (`\eqref{mq:P83k.Cm}`). -/
noncomputable def tetraShiftEquiv (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hcop : Nat.Coprime l 3) :
    Quiver.Equiv (ShiftVertex (TetraSmallVertex k) l) (TetraShiftVertex k l) :=
  let _ : NeZero l := ⟨by omega⟩
  let _ : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let _ : NeZero (3 ^ (k - 1)) := ⟨pow_ne_zero (k - 1) (by decide)⟩
  let _ : NeZero (3 ^ k * l) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let _ : NeZero (3 ^ (k - 1) * l) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l :=
    ZMod.chineseRemainder (Nat.Coprime.pow_left k hcop.symm)
  let e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l :=
    ZMod.chineseRemainder (Nat.Coprime.pow_left (k - 1) hcop.symm)
  let eVert : ShiftVertex (TetraSmallVertex k) l ≃ TetraShiftVertex k l :=
    { toFun := tetraShiftObjFun k l e3k e3km1
      invFun := tetraShiftObjInv k l e3k e3km1
      left_inv := by rintro ⟨i | i | s, j⟩ <;> simp [tetraShiftObjFun, tetraShiftObjInv]
      right_inv := by rintro (q | q | q) <;> simp [tetraShiftObjFun, tetraShiftObjInv] }
  { objEquiv := eVert
    homEquiv := fun {u v} ↦ by
      classical
      have hadj : (u.fst ⟶ v.fst) × PLift (v.snd = u.snd + 1) ≃
          Fin (if tetraShiftAdj k l (eVert u) (eVert v) then 1 else 0) := by
        have hiff : tetraSmallAdj k u.fst v.fst ∧ v.snd = u.snd + 1 ↔
            tetraShiftAdj k l (eVert u) (eVert v) := by
          have he3k_eq (x : ZMod (3 ^ k * l)) (a : ZMod (3 ^ k)) (b : ZMod l) :
              x = e3k.symm (a, b) ↔
                (ZMod.cast x : ZMod (3 ^ k)) = a ∧ (ZMod.cast x : ZMod l) = b := by
            change x = e3k.toEquiv.symm (a, b) ↔ _
            rw [Equiv.eq_symm_apply]
            change e3k x = (a, b) ↔ _
            dsimp [e3k]
            rw [Prod.ext_iff, chineseRemainder_fst, chineseRemainder_snd]
          have hsymm_add_one (a : ZMod (3 ^ k)) (b : ZMod l) :
              e3k.symm (a, b) + 1 = e3k.symm (a + 1, b + 1) := by
            rw [show (1 : ZMod (3 ^ k * l)) = e3k.symm (1, 1) from (map_one e3k.symm).symm,
              ← map_add]
            rfl
          have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          rcases u with ⟨i | i | s, j⟩ <;> rcases v with ⟨i' | i' | s', j'⟩
          · change (tetraSmallAdj k (.oneDim i) (.oneDim i') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i', j'⟩)
            simp [tetraShiftObjFun_oneDim, tetraSmallAdj_oneDim, tetraShiftAdj]
          · change (tetraSmallAdj k (.oneDim i) (.twoDim i') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i', j'⟩)
            rw [tetraShiftObjFun_oneDim, tetraShiftObjFun_twoDim]
            simp only [tetraSmallAdj_oneDim, tetraShiftAdj, TetraSmallVertex.twoDim.injEq,
              TetraShiftVertex.twoDim.injEq]
            rw [hsymm_add_one, e3k.symm.injective.eq_iff, Prod.ext_iff, ← finEquivZMod_mod_succ,
              (finEquivZMod (3 ^ k)).injective.eq_iff]
          · change (tetraSmallAdj k (.oneDim i) (.threeDim s') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s', j'⟩)
            simp [tetraShiftObjFun_oneDim, tetraShiftObjFun_threeDim, tetraSmallAdj_oneDim,
              tetraShiftAdj]
          · change (tetraSmallAdj k (.twoDim i) (.oneDim i') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i', j'⟩)
            rw [tetraShiftObjFun_twoDim, tetraShiftObjFun_oneDim]
            simp only [tetraSmallAdj_twoDim, tetraShiftAdj, TetraSmallVertex.oneDim.injEq,
              TetraShiftVertex.oneDim.injEq, reduceCtorEq, or_false]
            rw [hsymm_add_one, e3k.symm.injective.eq_iff, Prod.ext_iff, ← finEquivZMod_mod_succ,
              (finEquivZMod (3 ^ k)).injective.eq_iff]
          · change (tetraSmallAdj k (.twoDim i) (.twoDim i') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i', j'⟩)
            simp [tetraShiftObjFun_twoDim, tetraSmallAdj_twoDim, tetraShiftAdj]
          · change (tetraSmallAdj k (.twoDim i) (.threeDim s') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s', j'⟩)
            rw [tetraShiftObjFun_twoDim, tetraShiftObjFun_threeDim]
            simp only [tetraSmallAdj_twoDim, tetraShiftAdj, TetraSmallVertex.threeDim.injEq,
              TetraShiftVertex.threeDim.injEq, reduceCtorEq, false_or]
            change _ ↔ e3km1.toEquiv.symm (finEquivZMod (3 ^ (k - 1)) s', j') =
              ZMod.cast (e3k.symm (finEquivZMod (3 ^ k) i, j) + 1)
            rw [Equiv.symm_apply_eq, hsymm_add_one]
            change _ ↔ (finEquivZMod (3 ^ (k - 1)) s', j') =
              e3km1 (ZMod.cast (e3k.symm (finEquivZMod (3 ^ k) i + 1, j + 1)))
            have hstep :=
              cast_three_pow_mul_zmod hk hl (e3k.symm (finEquivZMod (3 ^ k) i + 1, j + 1))
            have heq_s : e3km1 (ZMod.cast (e3k.symm (finEquivZMod (3 ^ k) i + 1, j + 1))) =
                (ZMod.cast (finEquivZMod (3 ^ k) i + 1), j + 1) := by
              dsimp [e3km1]
              rw [Prod.ext_iff, chineseRemainder_fst, chineseRemainder_snd]
              refine ⟨?_, ?_⟩
              · rw [hstep.1]
                have hf : (ZMod.cast (e3k.symm (finEquivZMod (3 ^ k) i + 1, j + 1)) :
                    ZMod (3 ^ k)) = finEquivZMod (3 ^ k) i + 1 := by
                  have h1 := congrArg Prod.fst
                    (e3k.apply_symm_apply (finEquivZMod (3 ^ k) i + 1, j + 1))
                  dsimp [e3k] at h1
                  rwa [chineseRemainder_fst] at h1
                rw [hf]
              · rw [hstep.2]
                have h2 := congrArg Prod.snd
                  (e3k.apply_symm_apply (finEquivZMod (3 ^ k) i + 1, j + 1))
                dsimp [e3k] at h2
                rwa [chineseRemainder_snd] at h2
            rw [heq_s]
            have hcast_i : (ZMod.cast (finEquivZMod (3 ^ k) i + 1) : ZMod (3 ^ (k - 1))) =
                finEquivZMod (3 ^ (k - 1))
                  ⟨(i.val + 1) % 3 ^ (k - 1), Nat.mod_lt _ (NeZero.pos _)⟩ := by
              have hm : finEquivZMod (3 ^ k) i + 1 = ((i.val + 1 : ℕ) : ZMod (3 ^ k)) := by
                rw [finEquivZMod_apply]; push_cast; rfl
              rw [hm, ZMod.cast_natCast (pow_dvd_pow 3 (by omega)), finEquivZMod_apply]
              change ((i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) =
                (((i.val + 1) % 3 ^ (k - 1) : ℕ) : ZMod (3 ^ (k - 1)))
              conv_lhs => rw [← Nat.mod_add_div (i.val + 1) (3 ^ (k - 1))]
              rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
            rw [hcast_i, Prod.ext_iff, (finEquivZMod (3 ^ (k - 1))).injective.eq_iff]
          · change (tetraSmallAdj k (.threeDim s) (.oneDim i') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i', j'⟩)
            simp [tetraShiftObjFun_threeDim, tetraShiftObjFun_oneDim, tetraSmallAdj_threeDim,
              tetraShiftAdj]
          · change (tetraSmallAdj k (.threeDim s) (.twoDim i') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i', j'⟩)
            rw [tetraShiftObjFun_threeDim, tetraShiftObjFun_twoDim]
            simp only [tetraSmallAdj_threeDim, tetraShiftAdj, TetraSmallVertex.twoDim.injEq,
              TetraShiftVertex.twoDim.injEq]
            let q := e3km1.symm (finEquivZMod (3 ^ (k - 1)) s, j)
            change ((_ ∨ _ ∨ _) ∧ j' = j + 1) ↔
              e3k.symm (finEquivZMod (3 ^ k) i', j') = ((q.val + 1 : ℕ) : ZMod (3 ^ k * l)) ∨
              e3k.symm (finEquivZMod (3 ^ k) i', j') =
                ((3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l)) ∨
              e3k.symm (finEquivZMod (3 ^ k) i', j') =
                ((2 * 3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l))
            have hq_mod : q.val % 3 ^ (k - 1) = s.val := by
              have hfst : (q.val : ZMod (3 ^ (k - 1))) = (s.val : ZMod (3 ^ (k - 1))) := by
                have h1 := congrArg Prod.fst
                  (e3km1.apply_symm_apply (finEquivZMod (3 ^ (k - 1)) s, j))
                dsimp [q] at h1 ⊢
                dsimp [e3km1] at h1
                rw [chineseRemainder_fst, ZMod.cast_eq_val] at h1
                simpa [finEquivZMod_apply] using h1
              have hs_lt := s.isLt
              have hq_lt := Nat.mod_lt q.val (NeZero.pos (3 ^ (k - 1)))
              rw [← ZMod.val_natCast_of_lt hs_lt, ← ZMod.val_natCast_of_lt hq_lt]
              have hmod : ((q.val % 3 ^ (k - 1) : ℕ) : ZMod (3 ^ (k - 1))) =
                  (q.val : ZMod (3 ^ (k - 1))) := by
                conv_rhs => rw [← Nat.mod_add_div q.val (3 ^ (k - 1))]
                rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
              rw [hmod, hfst, ZMod.val_natCast_of_lt hs_lt]
            have hq_l : (q.val : ZMod l) = j := by
              have h2 := congrArg Prod.snd
                (e3km1.apply_symm_apply (finEquivZMod (3 ^ (k - 1)) s, j))
              dsimp [q] at h2 ⊢
              dsimp [e3km1] at h2
              rwa [chineseRemainder_snd, ZMod.cast_eq_val] at h2
            let d := q.val / 3 ^ (k - 1)
            have hq_decomp : q.val = d * 3 ^ (k - 1) + s.val := by
              have := Nat.div_add_mod q.val (3 ^ (k - 1))
              rw [hq_mod, mul_comm] at this
              exact this.symm
            have hsplit (a : ℕ) :
                (e3k.symm (finEquivZMod (3 ^ k) i', j') =
                  ((a * (3 ^ (k - 1) * l) + (q.val + 1) : ℕ) : ZMod (3 ^ k * l))) ↔
                (i'.val = ((a * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k ∧
                  j' = j + 1) := by
              rw [eq_comm, he3k_eq, finEquivZMod_apply]
              rw [ZMod.cast_natCast ⟨l, rfl⟩, ZMod.cast_natCast ⟨3 ^ k, mul_comm _ _⟩]
              have hl_eq : ((a * (3 ^ (k - 1) * l) + (q.val + 1) : ℕ) : ZMod l) = j + 1 := by
                push_cast
                rw [ZMod.natCast_self, mul_zero, mul_zero, zero_add, hq_l]
              have h3eq : ((a * (3 ^ (k - 1) * l) + (q.val + 1) : ℕ) : ZMod (3 ^ k)) =
                  (((a * l + d) * 3 ^ (k - 1) + (s.val + 1) : ℕ) : ZMod (3 ^ k)) := by
                congr 1; rw [hq_decomp]; ring
              have h3iff : (((a * l + d) * 3 ^ (k - 1) + (s.val + 1) : ℕ) : ZMod (3 ^ k)) =
                  (i'.val : ZMod (3 ^ k)) ↔
                  i'.val = ((a * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k := by
                constructor
                · intro h
                  have hv := congrArg ZMod.val h
                  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt i'.isLt] at hv
                  exact hv.symm
                · intro h
                  rw [h]
                  conv_lhs =>
                    rw [← Nat.mod_add_div ((a * l + d) * 3 ^ (k - 1) + (s.val + 1)) (3 ^ k)]
                  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
              rw [h3eq, h3iff, hl_eq]
              exact and_congr_right fun _ ↦ eq_comm
            have h0s := hsplit 0; have h1s := hsplit 1
            have h2s : (e3k.symm (finEquivZMod (3 ^ k) i', j') =
                  ((2 * 3 ^ (k - 1) * l + (q.val + 1) : ℕ) : ZMod (3 ^ k * l))) ↔
                (i'.val = ((2 * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k ∧
                  j' = j + 1) := by
              rw [mul_assoc 2 (3 ^ (k - 1)) l]
              exact hsplit 2
            simp only [zero_mul, zero_add, one_mul] at h0s h1s
            rw [h0s, h1s, h2s]
            have hf_bij : Function.Bijective (fun a : Fin 3 ↦
                (⟨(a.val * l + d) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
              refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ ha ↦ ?_, rfl⟩
              have hv := congrArg Fin.val ha
              dsimp at hv
              have hmod : (a₁.val * l + d : ℕ) ≡ (a₂.val * l + d) [MOD 3] := hv
              have hmul : (a₁.val * l : ℕ) ≡ (a₂.val * l) [MOD 3] :=
                Nat.ModEq.add_right_cancel' d hmod
              have ha12 : a₁.val ≡ a₂.val [MOD 3] :=
                Nat.ModEq.cancel_right_of_coprime hcop.symm hmul
              exact Fin.ext (by
                rw [← Nat.mod_eq_of_lt a₁.isLt, ← Nat.mod_eq_of_lt a₂.isLt]; exact ha12)
            have hmod3 (c : ℕ) :
                (c * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k =
                  ((c % 3) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k := by
              have hc : c * 3 ^ (k - 1) + (s.val + 1) =
                  3 ^ k * (c / 3) + ((c % 3) * 3 ^ (k - 1) + (s.val + 1)) := by
                have hdiv := Nat.div_add_mod c 3
                calc c * 3 ^ (k - 1) + (s.val + 1)
                    = (3 * (c / 3) + c % 3) * 3 ^ (k - 1) + (s.val + 1) := by rw [hdiv]
                  _ = (3 * 3 ^ (k - 1)) * (c / 3) +
                        ((c % 3) * 3 ^ (k - 1) + (s.val + 1)) := by ring
                  _ = 3 ^ k * (c / 3) + ((c % 3) * 3 ^ (k - 1) + (s.val + 1)) := by rw [h3k]
              rw [hc, Nat.mul_add_mod]
            have hleft :
                (i'.val = (s.val + 1) % 3 ^ k ∨
                  i'.val = (3 ^ (k - 1) + (s.val + 1)) % 3 ^ k ∨
                  i'.val = (2 * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k) ↔
                ∃ b : Fin 3, i'.val = (b.val * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k := by
              constructor
              · rintro (h | h | h)
                · exact ⟨0, by simpa using h⟩
                · exact ⟨1, by simpa using h⟩
                · exact ⟨2, by simpa using h⟩
              · rintro ⟨b, hb⟩
                fin_cases b
                · left; simpa using hb
                · right; left; simpa using hb
                · right; right; simpa using hb
            have hright :
                ((i'.val = ((0 * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k ∧ j' = j + 1) ∨
                  (i'.val = ((1 * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k ∧ j' = j + 1) ∨
                  (i'.val = ((2 * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k ∧ j' = j + 1)) ↔
                (∃ a : Fin 3,
                  i'.val = ((a.val * l + d) * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k) ∧
                  j' = j + 1 := by
              constructor
              · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
                · exact ⟨⟨0, h⟩, rfl⟩
                · exact ⟨⟨1, h⟩, rfl⟩
                · exact ⟨⟨2, h⟩, rfl⟩
              · rintro ⟨⟨a, ha⟩, rfl⟩
                fin_cases a
                · left; exact ⟨ha, rfl⟩
                · right; left; exact ⟨ha, rfl⟩
                · right; right; exact ⟨ha, rfl⟩
            have hfin_eq : ∀ p : Fin 3,
                (i' = ⟨(p.val * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k,
                  Nat.mod_lt _ (by positivity)⟩) ↔
                i'.val = (p.val * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k :=
              fun _ ↦ ⟨congrArg Fin.val, fun h ↦ Fin.ext h⟩
            have hi0 := hfin_eq 0
            have hi1 := hfin_eq 1
            have hi2 := hfin_eq 2
            simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.zero_mul, zero_add,
              show 1 % 3 = 1 by decide, one_mul, show 2 % 3 = 2 by decide] at hi0 hi1 hi2
            simp only [zero_mul, zero_add, one_mul] at hright
            rw [hi0, hi1, hi2, hleft, hright]
            constructor
            · rintro ⟨⟨b, hb⟩, rfl⟩
              obtain ⟨a, ha⟩ := hf_bij.surjective b
              refine ⟨⟨a, ?_⟩, rfl⟩
              rw [hmod3, show (a.val * l + d) % 3 = b.val from congrArg Fin.val ha, ← hb]
            · rintro ⟨⟨a, ha⟩, rfl⟩
              refine ⟨⟨⟨(a.val * l + d) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩, rfl⟩
              rw [← hmod3]; exact ha
          · change (tetraSmallAdj k (.threeDim s) (.threeDim s') ∧ j' = j + 1) ↔
              tetraShiftAdj k l (tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s, j⟩)
                (tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s', j'⟩)
            simp [tetraShiftObjFun_threeDim, tetraSmallAdj_threeDim, tetraShiftAdj]
        let _ : Fintype (u.fst ⟶ v.fst) := by
          change Fintype (Fin (if tetraSmallAdj k u.fst v.fst then 1 else 0))
          exact inferInstance
        have : Subsingleton (PLift (v.snd = u.snd + 1)) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
        let _ := Fintype.ofFinite ((u.fst ⟶ v.fst) × PLift (v.snd = u.snd + 1))
        refine Fintype.equivFinOfCardEq ?_
        rw [← Nat.card_eq_fintype_card, Nat.card_prod]
        change Nat.card (Fin (if tetraSmallAdj k u.fst v.fst then 1 else 0)) *
            Nat.card (PLift (v.snd = u.snd + 1)) = _
        rw [Nat.card_fin]
        by_cases hvs : v.snd = u.snd + 1
        · have e1 : PLift (v.snd = u.snd + 1) ≃ Fin 1 :=
            ⟨fun _ ↦ 0, fun _ ↦ ⟨hvs⟩, fun _ ↦ rfl, fun i ↦ Fin.ext (by omega)⟩
          rw [Nat.card_congr e1, Nat.card_fin, mul_one]
          by_cases hts : tetraSmallAdj k u.fst v.fst
          · have hsh := hiff.mp ⟨hts, hvs⟩
            simp [hts, hsh]
          · have hsh : ¬ tetraShiftAdj k l (eVert u) (eVert v) := fun h ↦ hts (hiff.mpr h).1
            simp [hts, hsh]
        · have : IsEmpty (PLift (v.snd = u.snd + 1)) := ⟨fun p ↦ hvs p.down⟩
          let _ : Fintype (PLift (v.snd = u.snd + 1)) := Fintype.ofIsEmpty
          have hsh : ¬ tetraShiftAdj k l (eVert u) (eVert v) := fun h ↦ hvs (hiff.mpr h).2
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, mul_zero, ite_eq_right hsh]
      exact hadj }

/-- Universal CRT `Quiver.Equiv` identifying `McKayQuiver ((tetraRho k hk 1).externalTensor
(cyclicIrrep l 1))` with `TetraShiftVertex k l` (`\eqref{mq:P83k.Cm}`) for all `k ≥ 1`, `l ≥ 1`
with `Coprime l 3`. -/
noncomputable def tetraShiftMcKayQuiverEquiv (k l : ℕ) (hk : 1 ≤ k) [NeZero l]
    (hcop : Nat.Coprime l 3) :
    Quiver.Equiv
      (Representation.McKayQuiver ((tetraRho k hk 1).externalTensor (cyclicIrrep l 1)))
      (TetraShiftVertex k l) :=
  qEquivTrans
    (mcKayQuiver_externalTensor_shiftEquiv (tetraRho k hk 1) l
      (tetraNatRepMcKayQuiverEquiv k hk))
    (tetraShiftEquiv k l hk (Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)) hcop)

/-- Real `U(2)` specialization of Remark 6.2: `McKayQuiver (u2NatRep (smallTetrahedralTwistedU2
k l))` is isomorphic to `TetraShiftVertex k l` for all `2 ≤ k`, `Odd l`, `Coprime l 3`. -/
noncomputable def smallTetrahedralTwisted_tetraShiftEquiv (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l 3) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralTwistedU2 k l)))
      (TetraShiftVertex k l) :=
  qEquivTrans (smallTetrahedralTwisted_mcKayQuiverEquiv k l hk hodd hcop)
    (tetraShiftEquiv k l (by omega) hodd.pos hcop)

/-- Paper's Remark 6.2 index formula `q = m * ((i - j) mod l) + i mod (m * l)`
(`MQ-QuotSing.tex` line 2134 at `m = 3^k` for the 1- and 2-dimensional representations). -/
@[expose] def paperRelabelIdx (m l : ℕ) (i : Fin m) (j : ZMod l) : ZMod (m * l) :=
  ((m * (((i.val : ZMod l) - j).val) + i.val : ℕ) : ZMod (m * l))

/-- Paper's Remark 6.2 index formula `q = 3^k * ((s - j) mod l) + s mod (3^(k-1) * l)` for the
3-dimensional representations (`MQ-QuotSing.tex` line 2141, resolving the unbound variable `i` to
`s` while preserving the paper's `3^k` coefficient). -/
@[expose] def paperRelabelThreeDimIdx (k l : ℕ) (s : Fin (3 ^ (k - 1))) (j : ZMod l) :
    ZMod (3 ^ (k - 1) * l) :=
  ((3 ^ k * (((s.val : ZMod l) - j).val) + s.val : ℕ) : ZMod (3 ^ (k - 1) * l))

/-- Paper's Remark 6.2 vertex relabeling `ShiftVertex (TetraSmallVertex k) l →
TetraShiftVertex k l`, using `paperRelabelIdx (3 ^ k) l` on `oneDim`/`twoDim` (`MQ-QuotSing.tex`
line 2134) and `paperRelabelThreeDimIdx k l` on `threeDim` (line 2141, with unbound `i` resolved
to `s`). -/
@[expose] def paperTetraRelabel (k l : ℕ) :
    ShiftVertex (TetraSmallVertex k) l → TetraShiftVertex k l
  | ⟨.oneDim i, j⟩ => .oneDim (paperRelabelIdx (3 ^ k) l i j)
  | ⟨.twoDim i, j⟩ => .twoDim (paperRelabelIdx (3 ^ k) l i j)
  | ⟨.threeDim s, j⟩ => .threeDim (paperRelabelThreeDimIdx k l s j)

/-- Positive congruence domain of Remark 6.2 (`i - j mod l` formula): whenever `l ∣ (m + 1)`
(for example `(m, l) = (9, 1)` in Fig 4 and `(9, 5)` in Fig 9), shifting `(i, j) ↦ (i + 1, j + 1)`
adds `+1` modulo `m * l`. -/
theorem paperRelabelIdx_shift_of_dvd {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hdvd : l ∣ m + 1) (i : Fin m) (j : ZMod l) :
    paperRelabelIdx m l ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ (j + 1) =
      paperRelabelIdx m l i j + 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero l := ⟨hl.ne'⟩
  have hdv_z : ((m + 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff (m + 1) l).mpr hdvd
  rcases Nat.lt_or_ge (i.val + 1) m with hi | hi
  · have hfin : (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    have hdiff : ((i.val + 1 : ℕ) : ZMod l) - (j + 1) = (i.val : ZMod l) - j := by
      push_cast; ring
    rw [hfin]
    dsimp [paperRelabelIdx]
    rw [hdiff]; push_cast; ring
  · have him : i.val + 1 = m := Nat.le_antisymm i.isLt hi
    have hfin : (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ :=
      Fin.ext (by simp [him])
    have hdiff : ((0 : ℕ) : ZMod l) - (j + 1) = ((i.val : ZMod l) - j) + 1 := by
      have hm1 : (m : ZMod l) + 1 = 0 := by exact_mod_cast hdv_z
      have him' : (i.val : ZMod l) + 1 = (m : ZMod l) := by
        rw [← Nat.cast_one, ← Nat.cast_add, him]
      linear_combination -him' - hm1
    rw [hfin]
    dsimp [paperRelabelIdx]
    rw [hdiff]
    set p : ZMod l := (i.val : ZMod l) - j
    have hm1 : ((m * p.val + i.val : ℕ) : ZMod (m * l)) + 1 =
        ((m * p.val + m : ℕ) : ZMod (m * l)) := by
      rw [← Nat.cast_one, ← Nat.cast_add, add_assoc, him]
    rw [hm1]
    simp only [Nat.cast_add, Nat.cast_mul]
    rcases Nat.lt_or_ge (p.val + 1) l with hp | hp
    · have hp1 : (p + 1).val = p.val + 1 := by
        have hpc : (p + 1 : ZMod l) = ((p.val + 1 : ℕ) : ZMod l) := by
          push_cast [ZMod.natCast_zmod_val]; rfl
        rw [hpc, ZMod.val_natCast_of_lt hp]
      rw [hp1]; push_cast; ring
    · have hpl : p.val + 1 = l := Nat.le_antisymm (ZMod.val_lt p) hp
      have hp0 : p + 1 = 0 := by
        have hpc : (p + 1 : ZMod l) = ((p.val + 1 : ℕ) : ZMod l) := by
          push_cast [ZMod.natCast_zmod_val]; rfl
        rw [hpc, hpl, ZMod.natCast_self]
      rw [hp0, ZMod.val_zero, Nat.cast_zero, mul_zero]
      have hml : (m : ZMod (m * l)) * (p.val : ZMod (m * l)) + (m : ZMod (m * l)) =
          ((m * l : ℕ) : ZMod (m * l)) := by
        norm_cast; rw [← mul_add_one, hpl]
      rw [hml, ZMod.natCast_self]

/-- Divisibility `l ∣ 3 ^ k + 1` with `1 ≤ k` implies `Nat.Coprime l 3`. -/
theorem coprime_three_of_dvd_three_pow_add_one {k l : ℕ} (hk : 1 ≤ k)
    (hdvd : l ∣ 3 ^ k + 1) : Nat.Coprime l 3 := by
  refine Nat.coprime_of_dvd fun p hp hpl hp3 ↦ ?_
  have h1 : p ∣ 3 ^ k + 1 := hpl.trans hdvd
  have h2 : p ∣ 3 ^ k := hp3.trans (by rw [← pow_one (3 : ℕ)]; exact pow_dvd_pow 3 hk)
  exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h1)

/-- Whenever `1 ≤ k`, `1 ≤ l`, and `l ∣ 3 ^ k + 1`, the paper's Remark 6.2 vertex relabeling
`paperTetraRelabel k l` agrees pointwise with `(tetraShiftEquiv k l hk hl hcop).objEquiv`. -/
theorem paperTetraRelabel_eq_tetraShiftEquiv (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdvd : l ∣ 3 ^ k + 1) (x : ShiftVertex (TetraSmallVertex k) l) :
    paperTetraRelabel k l x =
      (tetraShiftEquiv k l hk hl (coprime_three_of_dvd_three_pow_add_one hk hdvd)).objEquiv x := by
  let hcop : Nat.Coprime l 3 := coprime_three_of_dvd_three_pow_add_one hk hdvd
  let _ : NeZero l := ⟨by omega⟩
  let _ : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let _ : NeZero (3 ^ (k - 1)) := ⟨pow_ne_zero (k - 1) (by decide)⟩
  let e3k : ZMod (3 ^ k * l) ≃+* ZMod (3 ^ k) × ZMod l :=
    ZMod.chineseRemainder (Nat.Coprime.pow_left k hcop.symm)
  let e3km1 : ZMod (3 ^ (k - 1) * l) ≃+* ZMod (3 ^ (k - 1)) × ZMod l :=
    ZMod.chineseRemainder (Nat.Coprime.pow_left (k - 1) hcop.symm)
  have hdv : ((3 ^ k + 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff (3 ^ k + 1) l).mpr hdvd
  have h3k_neg : ((3 ^ k : ℕ) : ZMod l) = -1 := by
    rw [Nat.cast_add, Nat.cast_one] at hdv
    exact eq_neg_of_add_eq_zero_left hdv
  have h3k_idx (i : Fin (3 ^ k)) (j : ZMod l) :
      paperRelabelIdx (3 ^ k) l i j = e3k.symm (finEquivZMod (3 ^ k) i, j) := by
    apply e3k.injective
    rw [e3k.apply_symm_apply]
    dsimp [e3k, paperRelabelIdx]
    rw [Prod.ext_iff, chineseRemainder_fst, chineseRemainder_snd, finEquivZMod_apply]
    refine ⟨?_, ?_⟩
    · rw [ZMod.cast_natCast ⟨l, rfl⟩, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
        zero_add]
    · rw [ZMod.cast_natCast ⟨3 ^ k, mul_comm _ _⟩, Nat.cast_add, Nat.cast_mul, h3k_neg,
        ZMod.natCast_zmod_val]
      ring
  have h3km1_idx (s : Fin (3 ^ (k - 1))) (j : ZMod l) :
      paperRelabelThreeDimIdx k l s j = e3km1.symm (finEquivZMod (3 ^ (k - 1)) s, j) := by
    apply e3km1.injective
    rw [e3km1.apply_symm_apply]
    dsimp [e3km1, paperRelabelThreeDimIdx]
    rw [Prod.ext_iff, chineseRemainder_fst, chineseRemainder_snd, finEquivZMod_apply]
    have h3k_zero : ((3 ^ k : ℕ) : ZMod (3 ^ (k - 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff (3 ^ k) (3 ^ (k - 1))).mpr (pow_dvd_pow 3 (Nat.sub_le k 1))
    refine ⟨?_, ?_⟩
    · rw [ZMod.cast_natCast ⟨l, rfl⟩, Nat.cast_add, Nat.cast_mul, h3k_zero, zero_mul, zero_add]
    · rw [ZMod.cast_natCast ⟨3 ^ (k - 1), mul_comm _ _⟩, Nat.cast_add, Nat.cast_mul, h3k_neg,
        ZMod.natCast_zmod_val]
      ring
  rcases x with ⟨i | i | s, j⟩
  · change TetraShiftVertex.oneDim (paperRelabelIdx (3 ^ k) l i j) =
      tetraShiftObjFun k l e3k e3km1 ⟨.oneDim i, j⟩
    rw [tetraShiftObjFun_oneDim, h3k_idx]
  · change TetraShiftVertex.twoDim (paperRelabelIdx (3 ^ k) l i j) =
      tetraShiftObjFun k l e3k e3km1 ⟨.twoDim i, j⟩
    rw [tetraShiftObjFun_twoDim, h3k_idx]
  · change TetraShiftVertex.threeDim (paperRelabelThreeDimIdx k l s j) =
      tetraShiftObjFun k l e3k e3km1 ⟨.threeDim s, j⟩
    rw [tetraShiftObjFun_threeDim, h3km1_idx]

/-- Explicit `Quiver.Equiv` whose object map is definitionally `paperTetraRelabel k l` whenever
`1 ≤ k`, `1 ≤ l`, and `l ∣ 3 ^ k + 1` (`MQ-QuotSing.tex` Remark 6.2, `rem:MQ.Pk.Cm.RW`). -/
noncomputable def paperTetraRelabelEquiv (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdvd : l ∣ 3 ^ k + 1) :
    Quiver.Equiv (ShiftVertex (TetraSmallVertex k) l) (TetraShiftVertex k l) :=
  let e := tetraShiftEquiv k l hk hl (coprime_three_of_dvd_three_pow_add_one hk hdvd)
  have hfun : ∀ x, paperTetraRelabel k l x = e.objEquiv x :=
    paperTetraRelabel_eq_tetraShiftEquiv k l hk hl hdvd
  let eVert : ShiftVertex (TetraSmallVertex k) l ≃ TetraShiftVertex k l :=
    { toFun := paperTetraRelabel k l
      invFun := e.objEquiv.symm
      left_inv := fun x ↦ by rw [hfun x, e.objEquiv.symm_apply_apply]
      right_inv := fun y ↦ by rw [hfun, e.objEquiv.apply_symm_apply] }
  { objEquiv := eVert
    homEquiv := fun {a b} ↦
      have hhom : (e.objEquiv a ⟶ e.objEquiv b) = (eVert a ⟶ eVert b) := by
        change (e.objEquiv a ⟶ e.objEquiv b) =
          (paperTetraRelabel k l a ⟶ paperTetraRelabel k l b)
        rw [← hfun a, ← hfun b]
      e.homEquiv.trans (Equiv.cast hhom) }

/-- Pointwise formula for `(paperTetraRelabelEquiv k l hk hl hdvd).objEquiv`. -/
theorem paperTetraRelabelEquiv_apply (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdvd : l ∣ 3 ^ k + 1) (x : ShiftVertex (TetraSmallVertex k) l) :
    (paperTetraRelabelEquiv k l hk hl hdvd).objEquiv x = paperTetraRelabel k l x := by
  rfl

/-- **Figure 9 (`fig:MQ.Pk.Cm`) & Remark 6.2 (`rem:MQ.Pk.Cm.RW`) validation (`k = 2, l = 5`)**:
since `5 ∣ (3 ^ 2 + 1)`, the paper's `i - j mod l` renaming (`paperTetraRelabel 2 5`) yields an
exact `Quiver.Equiv` (`paperTetraRelabelEquiv 2 5`), sending `(ϱ_8, β_0) → (ς_0, β_1)` to the
valid arrow `ϱ̃_{35} → ς̃_6` in `TetraShiftVertex 2 5`. -/
theorem rem_MQ_Pk_Cm_RW_fig9_valid :
    Odd 5 ∧ Nat.Coprime 5 3 ∧ 5 ∣ 3 ^ 2 + 1 ∧
    let e := paperTetraRelabelEquiv 2 5 (by decide) (by decide) (by decide)
    (∀ x, e.objEquiv x = paperTetraRelabel 2 5 x) ∧
    let u : ShiftVertex (TetraSmallVertex 2) 5 := ⟨.twoDim ⟨8, by decide⟩, 0⟩
    let v : ShiftVertex (TetraSmallVertex 2) 5 := ⟨.threeDim ⟨0, by decide⟩, 1⟩
    paperTetraRelabel 2 5 u = .twoDim 35 ∧
    paperTetraRelabel 2 5 v = .threeDim 6 ∧
    Nonempty (u ⟶ v) ∧
    Nonempty (paperTetraRelabel 2 5 u ⟶ paperTetraRelabel 2 5 v) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro e
  refine ⟨fun x ↦ by
    dsimp only [e]
    exact paperTetraRelabelEquiv_apply 2 5 (by decide) (by decide) (by decide) x, ?_⟩
  intro u v
  have hadj : tetraSmallAdj 2 u.fst v.fst := by
    dsimp [u, v]
    rw [tetraSmallAdj_twoDim]
    right
    exact congrArg _ (Fin.ext (by decide))
  have huv : u ⟶ v := (⟨0, by simp [hadj]⟩, ⟨rfl⟩)
  have hu : paperTetraRelabel 2 5 u = .twoDim 35 := by
    dsimp [u, paperTetraRelabel, paperRelabelIdx]
    have h1 : (((3 ^ 2 * ((8 : ZMod 5) - 0).val + 8 : ℕ) : ZMod (3 ^ 2 * 5))) = 35 := by decide
    exact congrArg TetraShiftVertex.twoDim h1
  have hv : paperTetraRelabel 2 5 v = .threeDim 6 := by
    dsimp [v, paperTetraRelabel, paperRelabelThreeDimIdx]
    have h2 : (((3 ^ 2 * ((0 : ZMod 5) - 1).val + 0 : ℕ) : ZMod (3 ^ (2 - 1) * 5))) = 6 := by
      decide
    exact congrArg TetraShiftVertex.threeDim h2
  have hhom : Nonempty (paperTetraRelabel 2 5 u ⟶ paperTetraRelabel 2 5 v) := by
    rw [← paperTetraRelabelEquiv_apply 2 5 (by decide) (by decide) (by decide) u,
      ← paperTetraRelabelEquiv_apply 2 5 (by decide) (by decide) (by decide) v]
    exact ⟨e.homEquiv huv⟩
  exact ⟨hu, hv, ⟨huv⟩, hhom⟩

/-- **Remark 6.2 (`rem:MQ.Pk.Cm.RW`) Discrepancy (`k = 2, l = 7`)**: the parameter
`(k, l) = (2, 7)` satisfies every hypothesis (`2 ≤ k`, `Odd l`, `Coprime l 3`) of the small
tetrahedral family, yet the paper's `i - j mod l` renaming sends `(α_8, β_0) → (ϱ_0, β_1)` to
`α̃_{17}` and `ϱ̃_{54}`, which have zero arrows in `TetraShiftVertex 2 7` (`54 ≠ 18`). -/
theorem rem_MQ_Pk_Cm_RW_counterexample_k2_l7 :
    Odd 7 ∧ Nat.Coprime 7 3 ∧
    let u : ShiftVertex (TetraSmallVertex 2) 7 := ⟨.oneDim ⟨8, by decide⟩, 0⟩
    let v : ShiftVertex (TetraSmallVertex 2) 7 := ⟨.twoDim ⟨0, by decide⟩, 1⟩
    Nonempty (u ⟶ v) ∧ IsEmpty (paperTetraRelabel 2 7 u ⟶ paperTetraRelabel 2 7 v) := by
  refine ⟨by decide, by decide, ⟨⟨0, by simp [tetraSmallAdj_oneDim]⟩, ⟨rfl⟩⟩, ?_⟩
  dsimp [paperTetraRelabel, paperRelabelIdx]
  change IsEmpty (Fin (if tetraShiftAdj 2 7 _ _ then 1 else 0))
  have hf : ¬ tetraShiftAdj 2 7 (.oneDim (17 : ZMod 63)) (.twoDim (54 : ZMod 63)) := by decide
  have h1 : (((9 * ((8 : ZMod 7) - 0).val + 8 : ℕ) : ZMod 63)) = 17 := by decide
  have h2 : (((9 * ((0 : ZMod 7) - 1).val : ℕ) : ZMod 63)) = 54 := by decide
  have hadj : ¬ tetraShiftAdj 2 7
      (.oneDim (((9 * ((8 : ZMod 7) - 0).val + 8 : ℕ) : ZMod 63)))
      (.twoDim (((9 * ((0 : ZMod 7) - 1).val : ℕ) : ZMod 63))) := by
    rw [h1, h2]; exact hf
  change IsEmpty (Fin (if tetraShiftAdj 2 7
      (.oneDim (((9 * ((8 : ZMod 7) - 0).val + 8 : ℕ) : ZMod 63)))
      (.twoDim (((9 * ((0 : ZMod 7) - 1).val : ℕ) : ZMod 63))) then 1 else 0))
  rw [ite_eq_right hadj]; exact Fin.isEmpty

end Remark62TetraShift

end Papers.arxiv_2507_23171
