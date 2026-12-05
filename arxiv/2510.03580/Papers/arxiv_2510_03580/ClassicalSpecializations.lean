module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.MaxLength
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Group Order and Classical Specializations of Imprimitive Complex Reflection Groups

Order formula $|G(m, p, n)| = m^n n! / p$ for $p \mid m$ and explicit `MulEquiv` specializations
identifying $G(1, 1, n) \simeq S_n$, $G(2, 1, n) \simeq B_n$, $G(2, 2, n) \simeq D_n$
(`evenSignSubgroup n`), $G(m, m, 2) \simeq D_m$ (`DihedralGroup m`), and $G(2, 2, 2)$ as a Klein
four-group (`IsKleinFour`), proved under standard Lean axioms.

## Main declarations

- `equivariantWreathPermEquivProd`, `card_equivariantWreathPerm`, `natCard_imprimitiveGroupG1`,
  `card_imprimitiveWreathSubgroup`, `natCard_imprimitiveGroupG`,
  `natCard_imprimitiveGroupG_of_dvd`.
- `imprimitiveGroupGOneOneMulEquivPerm`, `imprimitiveGroupGTwoOneMulEquivSignedPerm`,
  `evenSignSubgroup`, `imprimitiveGroupGTwoTwoMulEquivEvenSign`, `card_evenSignSubgroup`.
- `dihedralGroupMulEquivImprimitiveGroupG`, `dihedralGroupMulEquivImprimitiveWreath`,
  `isKleinFour_imprimitiveGroupG_two_two_two`, `instIsKleinFourImprimitiveWreathTwoTwoTwo`,
  `instIsKleinFourEvenSignSubgroupTwo`, `evenSignSubgroup_three_witness`.

## Source correspondence

Corresponds to Section 1 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 101–111).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section ClassicalSpecializationsAndOrder

/-- Canonical bijection between `EquivariantWreathPerm m n` (`0 < m`) and
`(Fin n → Fin m) × Equiv.Perm (Fin n)` recording base-element exponents and coordinates. -/
noncomputable def equivariantWreathPermEquivProd {m : ℕ} (hm : 0 < m) (n : ℕ) :
    EquivariantWreathPerm m n ≃ (Fin n → Fin m) × Equiv.Perm (Fin n) where
  toFun w :=
    (fun j ↦ (w.1 (WreathElem.baseElem hm j)).expOf,
      Equiv.ofBijective (fun j ↦ (w.1 (WreathElem.baseElem hm j)).coordOf)
        (Finite.injective_iff_bijective.mp
          (EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w)))
  invFun p :=
    EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (p.1 j) (p.2 j))
      (show Function.Injective fun j ↦ (WreathElem.mk (p.1 j) (p.2 j)).coordOf from
        fun _ _ h ↦ p.2.injective (by simpa only [WreathElem.coordOf_mk hm] using h))
  left_inv w := wreathPerm_eq_of_eqOn_base hm fun j ↦ by
    dsimp only
    rw [ofBaseFn_apply_baseElem]
    exact WreathElem.mk_expOf_coordOf hm (w.1 (WreathElem.baseElem hm j))
  right_inv p := Prod.ext
    (funext fun j ↦ by dsimp only; rw [ofBaseFn_apply_baseElem, WreathElem.expOf_mk hm])
    (Equiv.Perm.ext fun j ↦ by
      change ((EquivariantWreathPerm.ofBaseFn hm _ _).1 (WreathElem.baseElem hm j)).coordOf = p.2 j
      rw [ofBaseFn_apply_baseElem, WreathElem.coordOf_mk hm])

@[simp, grind =] theorem fst_equivariantWreathPermEquivProd {m : ℕ} (hm : 0 < m) (n : ℕ)
    (w : EquivariantWreathPerm m n) (j : Fin n) :
    (equivariantWreathPermEquivProd hm n w).1 j = (w.1 (WreathElem.baseElem hm j)).expOf := rfl

@[simp, grind =] theorem snd_equivariantWreathPermEquivProd {m : ℕ} (hm : 0 < m) (n : ℕ)
    (w : EquivariantWreathPerm m n) (j : Fin n) :
    (equivariantWreathPermEquivProd hm n w).2 j = (w.1 (WreathElem.baseElem hm j)).coordOf := rfl

/-- Cardinality of the generalized symmetric group `EquivariantWreathPerm m n` (`0 < m`):
`m ^ n * n!`. -/
theorem card_equivariantWreathPerm {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Fintype.card (EquivariantWreathPerm m n) = m ^ n * n.factorial := by
  rw [Fintype.card_congr (equivariantWreathPermEquivProd hm n), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Order of $G(m, 1, n)$ (`Arxiv.tex` line 105): `Nat.card (imprimitiveGroupG1 ℂ (Fin n) m) =
m ^ n * n!` when `[NeZero m]`. -/
theorem natCard_imprimitiveGroupG1 (m n : ℕ) [NeZero m] :
    Nat.card (imprimitiveGroupG1 ℂ (Fin n) m) = m ^ n * n.factorial := by
  rw [Nat.card_congr (imprimitiveGroupG1MulEquiv m n).toEquiv, Nat.card_eq_fintype_card,
    card_equivariantWreathPerm (NeZero.pos m) n]

/-- Finite type structure on `imprimitiveWreathSubgroup d p n` when `[NeZero (d * p)]`. -/
noncomputable instance instFintypeImprimitiveWreathSubgroup (d p n : ℕ) [NeZero (d * p)] :
    Fintype (imprimitiveWreathSubgroup d p n) :=
  Fintype.ofFinite _

private lemma mod_complement_add_dvd {p : ℕ} (hp : 0 < p) (S : ℕ) :
    p ∣ (p - S % p) % p + S := by
  have hmod_lt : S % p < p := Nat.mod_lt S hp
  have hdiv := (Nat.div_add_mod S p).symm
  by_cases h0 : S % p = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add]
    exact ⟨S / p, by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega : p - S % p < p)]
    exact ⟨S / p + 1, by rw [mul_add, mul_one]; omega⟩

private lemma eq_of_lt_of_add_dvd {p r₁ r₂ S : ℕ} (hr₁ : r₁ < p) (hr₂ : r₂ < p)
    (h₁ : p ∣ r₁ + S) (h₂ : p ∣ r₂ + S) : r₁ = r₂ := by
  have hmod : Nat.ModEq p (r₁ + S) (r₂ + S) := by
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd h₁, Nat.mod_eq_zero_of_dvd h₂]
  exact (hmod.add_right_cancel' S).eq_of_lt_of_lt hr₁ hr₂

private def divSumEquiv {d p : ℕ} (hp : 0 < p) (k : ℕ) :
    {e : Fin (k + 1) → Fin (d * p) // p ∣ ∑ j : Fin (k + 1), (e j).val} ≃
      Fin d × (Fin k → Fin (d * p)) where
  toFun e := (⟨(e.1 0).val / p, Nat.div_lt_of_lt_mul (mul_comm d p ▸ (e.1 0).isLt)⟩,
    fun i ↦ e.1 i.succ)
  invFun qr :=
    let S := ∑ i : Fin k, (qr.2 i).val; let rem := (p - S % p) % p
    have hrem : rem < p := Nat.mod_lt _ hp
    have hlt : qr.1.val * p + rem < d * p :=
      calc qr.1.val * p + rem < qr.1.val * p + p := Nat.add_lt_add_left hrem _
        _ = (qr.1.val + 1) * p := (Nat.succ_mul qr.1.val p).symm
        _ ≤ d * p := Nat.mul_le_mul_right p qr.1.isLt
    ⟨Fin.cons ⟨qr.1.val * p + rem, hlt⟩ qr.2, by
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      change p ∣ qr.1.val * p + rem + S; rw [add_assoc]
      exact dvd_add (dvd_mul_left p qr.1.val) (mod_complement_add_dvd hp S)⟩
  left_inv e := Subtype.ext <| funext fun j ↦ by
    dsimp only; refine Fin.cases ?_ (fun i ↦ Fin.cons_succ _ _ i) j
    rw [Fin.cons_zero]; apply Fin.ext; dsimp only
    set S := ∑ i : Fin k, (e.1 i.succ).val; set rem := (p - S % p) % p
    have he_sum : p ∣ (e.1 0).val + S := by have h := e.2; rwa [Fin.sum_univ_succ] at h
    have hdiv_e := (Nat.div_add_mod (e.1 0).val p).symm
    have hdvd_mod : p ∣ (e.1 0).val % p + S := by
      have h' : (e.1 0).val + S = p * ((e.1 0).val / p) + ((e.1 0).val % p + S) := by omega
      exact (Nat.dvd_add_right (dvd_mul_right p _)).mp (h' ▸ he_sum)
    have hrem_eq : rem = (e.1 0).val % p := eq_of_lt_of_add_dvd (Nat.mod_lt _ hp)
      (Nat.mod_lt _ hp) (mod_complement_add_dvd hp S) hdvd_mod
    rw [hrem_eq, mul_comm ((e.1 0).val / p) p]; omega
  right_inv qr := Prod.ext
    (Fin.ext <| by
      dsimp only; rw [Fin.cons_zero]; dsimp only
      rw [mul_comm qr.1.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), add_zero])
    (funext fun i ↦ by dsimp only; exact Fin.cons_succ _ _ i)

/-- Multiplication-cleared order formula for `imprimitiveWreathSubgroup d p n` (`Arxiv.tex`
line 101): for `[NeZero (d * p)]` and `0 < n`,
`Fintype.card (imprimitiveWreathSubgroup d p n) * p = (d * p) ^ n * n!`. -/
theorem card_imprimitiveWreathSubgroup_mul (d p : ℕ) [NeZero (d * p)] {n : ℕ} (hn : 0 < n) :
    Fintype.card (imprimitiveWreathSubgroup d p n) * p = (d * p) ^ n * n.factorial := by
  classical
  have hm : 0 < d * p := NeZero.pos (d * p); have hp : 0 < p := Nat.pos_of_mul_pos_left hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let eqv1 : imprimitiveWreathSubgroup d p (k + 1) ≃
      {e : Fin (k + 1) → Fin (d * p) // p ∣ ∑ j : Fin (k + 1), (e j).val} ×
        Equiv.Perm (Fin (k + 1)) :=
    { toFun := fun w ↦ (⟨(equivariantWreathPermEquivProd hm (k + 1) w.1).1, by
          have hw := mem_imprimitiveWreathSubgroup_iff.mp w.2; rwa [epsilonSum_def] at hw⟩,
        (equivariantWreathPermEquivProd hm (k + 1) w.1).2)
      invFun := fun pair ↦ ⟨(equivariantWreathPermEquivProd hm (k + 1)).symm (pair.1.1, pair.2), by
          rw [mem_imprimitiveWreathSubgroup_iff, epsilonSum_def]
          have hfst : ∀ j : Fin (k + 1),
              (((equivariantWreathPermEquivProd hm (k + 1)).symm (pair.1.1, pair.2)).1
                (WreathElem.baseElem hm j)).expOf = pair.1.1 j := fun j ↦ by
            rw [← fst_equivariantWreathPermEquivProd hm (k + 1), Equiv.apply_symm_apply]
          simp_rw [hfst]; exact pair.1.2⟩
      left_inv := fun w ↦ Subtype.ext <|
        (equivariantWreathPermEquivProd hm (k + 1)).symm_apply_apply w.1
      right_inv := fun pair ↦ by
        dsimp only
        have h := (equivariantWreathPermEquivProd hm (k + 1)).apply_symm_apply (pair.1.1, pair.2)
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2 }
  rw [Fintype.card_congr eqv1, Fintype.card_prod, Fintype.card_congr (divSumEquiv hp k),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fin]
  calc d * (d * p) ^ k * (k + 1).factorial * p
      = (d * p) * (d * p) ^ k * (k + 1).factorial := by ring
    _ = (d * p) ^ (k + 1) * (k + 1).factorial := by rw [pow_succ']

/-- Exact order formula for `imprimitiveWreathSubgroup d p n` (`Arxiv.tex` line 101):
for `[NeZero (d * p)]` and `0 < n`,
`Fintype.card (imprimitiveWreathSubgroup d p n) = (d * p) ^ n * n! / p`. -/
theorem card_imprimitiveWreathSubgroup (d p : ℕ) [NeZero (d * p)] {n : ℕ} (hn : 0 < n) :
    Fintype.card (imprimitiveWreathSubgroup d p n) = (d * p) ^ n * n.factorial / p := by
  have hp : 0 < p := Nat.pos_of_mul_pos_left (NeZero.pos (d * p))
  rw [← card_imprimitiveWreathSubgroup_mul d p hn, Nat.mul_div_cancel _ hp]

/-- Order of the Shephard–Todd group $G(dp, p, n)$ (`Arxiv.tex` line 101):
`Nat.card (imprimitiveGroupG ℂ (Fin n) d p) = (d * p) ^ n * n! / p` for `[NeZero (d * p)]` and
`0 < n`. -/
theorem natCard_imprimitiveGroupG (d p : ℕ) [NeZero (d * p)] {n : ℕ} (hn : 0 < n) :
    Nat.card (imprimitiveGroupG ℂ (Fin n) d p) = (d * p) ^ n * n.factorial / p := by
  rw [Nat.card_congr (imprimitiveGroupGMulEquiv d p n).toEquiv, Nat.card_eq_fintype_card,
    card_imprimitiveWreathSubgroup d p hn]

/-- Order of $G(m, p, n)$ in $(m, p, n)$ parameterization (`Arxiv.tex` line 101):
for positive integers `m, p, n` with `p ∣ m`,
`Nat.card (imprimitiveGroupG ℂ (Fin n) (m / p) p) = m ^ n * n! / p` and `p ∣ m ^ n * n!`. -/
theorem natCard_imprimitiveGroupG_of_dvd {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) (hdvd : p ∣ m) :
    Nat.card (imprimitiveGroupG ℂ (Fin n) (m / p) p) = m ^ n * n.factorial / p ∧
      p ∣ m ^ n * n.factorial := by
  have hmp : (m / p) * p = m := Nat.div_mul_cancel hdvd
  have hnz : NeZero ((m / p) * p) := ⟨by rw [hmp]; exact hm.ne'⟩
  refine ⟨by rw [natCard_imprimitiveGroupG (m / p) p hn, hmp], ?_⟩
  exact dvd_mul_of_dvd_left (hdvd.trans (dvd_pow_self m hn.ne')) _

/-- Type $A_n$ specialization (`Arxiv.tex` line 103): $G(1, 1, n) \simeq^* S_n$. -/
noncomputable def imprimitiveGroupGOneOneMulEquivPerm (n : ℕ) :
    imprimitiveGroupG ℂ (Fin n) 1 1 ≃* Equiv.Perm (Fin n) :=
  (imprimitiveGroupGMulEquiv 1 1 n).trans
    (((MulEquiv.subgroupCongr (by
      ext w
      rw [mem_imprimitiveWreathSubgroup_iff]
      exact ⟨fun _ ↦ Subgroup.mem_top w, fun _ ↦ one_dvd _⟩)).trans Subgroup.topEquiv).trans
      (permMulEquivEquivariantWreathPermOne n).symm)

/-- Type $B_n$ specialization (`Arxiv.tex` line 106): $G(2, 1, n) \simeq^* \mathrm{SignedPerm}\, n$.
-/
noncomputable def imprimitiveGroupGTwoOneMulEquivSignedPerm (n : ℕ) :
    imprimitiveGroupG ℂ (Fin n) 2 1 ≃* SignedPerm n :=
  (imprimitiveGroupGMulEquiv 2 1 n).trans
    (((MulEquiv.subgroupCongr (by
      ext w
      rw [mem_imprimitiveWreathSubgroup_iff]
      exact ⟨fun _ ↦ Subgroup.mem_top w, fun _ ↦ one_dvd _⟩)).trans Subgroup.topEquiv).trans
      (signedPermMulEquivEquivariantWreathPermTwo n).symm)

/-- Under `signedPermMulEquivEquivariantWreathPermTwo`, the root-exponent sum `epsilonSum` equals
the number of negative coordinates `{k | a.sign k = true}`. -/
@[simp, grind =] theorem epsilonSum_signedPermMulEquiv (n : ℕ) (hm : 0 < 2) (a : SignedPerm n) :
    epsilonSum hm (signedPermMulEquivEquivariantWreathPermTwo n a) =
      (Finset.univ.filter fun k : Fin n ↦ a.sign k = true).card := by
  rw [epsilonSum_def]
  have hm_eq : hm = (by decide : 0 < 2) := Subsingleton.elim _ _
  rw [hm_eq]
  simp only [signedPermMulEquivEquivariantWreathPermTwo_apply_baseElem,
    WreathElem.expOf_mk (by decide : 0 < 2)]
  have hval : ∀ j : Fin n, ((if a.sign j then (1 : Fin 2) else 0)).val =
      if a.sign j = true then 1 else 0 := fun j ↦ by cases a.sign j <;> rfl
  simp_rw [hval, Finset.sum_boole, Nat.cast_id]

private lemma card_filter_comp_perm {n : ℕ} (u : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun k : Fin n ↦ u (σ k) = true).card =
      (Finset.univ.filter fun k : Fin n ↦ u k = true).card := by
  simp_rw [Finset.card_filter]
  exact Fintype.sum_equiv σ (fun k ↦ if u (σ k) = true then 1 else 0)
    (fun k ↦ if u k = true then 1 else 0) fun _ ↦ rfl

private lemma card_filter_xor_add_two_mul {n : ℕ} (u v : Fin n → Bool) :
    (Finset.univ.filter fun k : Fin n ↦ xor (u k) (v k) = true).card +
        2 * (Finset.univ.filter fun k : Fin n ↦ u k = true ∧ v k = true).card =
      (Finset.univ.filter fun k : Fin n ↦ u k = true).card +
        (Finset.univ.filter fun k : Fin n ↦ v k = true).card := by
  simp_rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases u k <;> cases v k <;> decide

/-- The type $D_n$ even-sign subgroup of `SignedPerm n` (`Arxiv.tex` line 107), consisting of
signed permutations with an even number of negative coordinates. -/
def evenSignSubgroup (n : ℕ) : Subgroup (SignedPerm n) where
  carrier := {a : SignedPerm n | Even (Finset.univ.filter fun k : Fin n ↦ a.sign k = true).card}
  one_mem' := by
    change Even (Finset.univ.filter fun k : Fin n ↦ (1 : SignedPerm n).sign k = true).card
    simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨c₁, hc₁⟩
    rcases hb with ⟨c₂, hc₂⟩
    have hxor := card_filter_xor_add_two_mul (fun k ↦ a.sign (b.perm k)) b.sign
    rw [card_filter_comp_perm a.sign b.perm, hc₁, hc₂] at hxor
    change Even (Finset.univ.filter fun k : Fin n ↦ (a * b).sign k = true).card
    simp only [SignedPerm.mul_sign]
    exact ⟨c₁ + c₂ -
      (Finset.univ.filter fun k ↦ a.sign (b.perm k) = true ∧ b.sign k = true).card, by omega⟩
  inv_mem' {a} ha := by
    change Even (Finset.univ.filter fun k : Fin n ↦ a⁻¹.sign k = true).card
    simp only [SignedPerm.inv_sign, card_filter_comp_perm]
    exact ha

theorem evenSignSubgroup_def (n : ℕ) :
    (evenSignSubgroup n : Set (SignedPerm n)) =
      {a : SignedPerm n | Even (Finset.univ.filter fun k : Fin n ↦ a.sign k = true).card} := rfl

@[simp, grind =] theorem mem_evenSignSubgroup_iff {n : ℕ} {a : SignedPerm n} :
    a ∈ evenSignSubgroup n ↔
      Even (Finset.univ.filter fun k : Fin n ↦ a.sign k = true).card := Iff.rfl

/-- Decidable membership in `evenSignSubgroup n`. -/
instance instDecidablePredMemEvenSignSubgroup (n : ℕ) :
    DecidablePred (· ∈ evenSignSubgroup n) :=
  fun a ↦ decidable_of_iff
    (Even (Finset.univ.filter fun k : Fin n ↦ a.sign k = true).card)
    mem_evenSignSubgroup_iff.symm

/-- Fintype structure on `evenSignSubgroup n`. -/
instance instFintypeEvenSignSubgroup (n : ℕ) : Fintype (evenSignSubgroup n) :=
  Subtype.fintype _

/-- `signedPermMulEquivEquivariantWreathPermTwo` maps `evenSignSubgroup n` onto
`imprimitiveWreathSubgroup 1 2 n`. -/
theorem map_evenSignSubgroup_signedPermMulEquiv (n : ℕ) :
    (evenSignSubgroup n).map (signedPermMulEquivEquivariantWreathPermTwo n).toMonoidHom =
      imprimitiveWreathSubgroup 1 2 n := by
  ext w
  rw [Subgroup.mem_map, mem_imprimitiveWreathSubgroup_iff]
  refine ⟨?_, fun hdvd ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, epsilonSum_signedPermMulEquiv]
    exact even_iff_two_dvd.mp (mem_evenSignSubgroup_iff.mp ha)
  · refine ⟨(signedPermMulEquivEquivariantWreathPermTwo n).symm w, ?_,
      (signedPermMulEquivEquivariantWreathPermTwo n).apply_symm_apply w⟩
    rw [mem_evenSignSubgroup_iff, even_iff_two_dvd,
      ← epsilonSum_signedPermMulEquiv n (NeZero.pos (1 * 2)), MulEquiv.apply_symm_apply]
    exact hdvd

/-- Group isomorphism between `evenSignSubgroup n` and `imprimitiveWreathSubgroup 1 2 n`. -/
noncomputable def evenSignSubgroupMulEquivImprimitiveWreath (n : ℕ) :
    evenSignSubgroup n ≃* imprimitiveWreathSubgroup 1 2 n :=
  ((evenSignSubgroup n).equivMapOfInjective
    (signedPermMulEquivEquivariantWreathPermTwo n).toMonoidHom
    (signedPermMulEquivEquivariantWreathPermTwo n).injective).trans
    (MulEquiv.subgroupCongr (map_evenSignSubgroup_signedPermMulEquiv n))

@[simp, grind =] theorem coe_evenSignSubgroupMulEquivImprimitiveWreath (n : ℕ)
    (a : evenSignSubgroup n) :
    (evenSignSubgroupMulEquivImprimitiveWreath n a : EquivariantWreathPerm 2 n) =
      signedPermMulEquivEquivariantWreathPermTwo n a.1 := rfl

/-- Type $D_n$ specialization (`Arxiv.tex` line 107):
$G(2, 2, n) \simeq^* \mathrm{evenSignSubgroup}\, n$. -/
noncomputable def imprimitiveGroupGTwoTwoMulEquivEvenSign (n : ℕ) :
    imprimitiveGroupG ℂ (Fin n) 1 2 ≃* evenSignSubgroup n :=
  (imprimitiveGroupGMulEquiv 1 2 n).trans (evenSignSubgroupMulEquivImprimitiveWreath n).symm

/-- Order of the type $D_n$ group `evenSignSubgroup n` (`0 < n`): `2 ^ (n - 1) * n!`. -/
theorem card_evenSignSubgroup {n : ℕ} (hn : 0 < n) :
    Fintype.card (evenSignSubgroup n) = 2 ^ (n - 1) * n.factorial := by
  rw [Fintype.card_congr (evenSignSubgroupMulEquivImprimitiveWreath n).toEquiv]
  apply Nat.mul_right_cancel (by decide : 0 < 2)
  rw [card_imprimitiveWreathSubgroup_mul 1 2 hn, one_mul]
  calc 2 ^ n * n.factorial
      = (2 ^ (n - 1) * 2) * n.factorial := by rw [← pow_succ, Nat.sub_add_cancel hn]
    _ = 2 ^ (n - 1) * n.factorial * 2 := by ring

/-- Dihedral specialization (`Arxiv.tex` line 108): for `[NeZero m]`, $G(m, m, 2)$ is isomorphic
to the dihedral group `DihedralGroup m` of order `2 * m`. -/
noncomputable def dihedralGroupMulEquivImprimitiveGroupG (m : ℕ) [NeZero m] :
    DihedralGroup m ≃* imprimitiveGroupG ℂ (Fin 2) 1 m := by
  have hm : 0 < m := NeZero.pos m; have hnz1m : NeZero (1 * m) := ⟨by rw [one_mul]; exact hm.ne'⟩
  let ζ : ℂˣ := primRootUnits m; have hprim := isPrimitiveRoot_primRootUnits hm.ne'
  let ξ : rootsOfUnity (1 * m) ℂ :=
    ⟨ζ, (mem_rootsOfUnity (1 * m) ζ).mpr (by rw [one_mul]; exact hprim.pow_eq_one)⟩
  let s₀ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := monomialSwapLinearEquiv (0 : Fin 2) 1 1
  let t₀ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := monomialSwapLinearEquiv (0 : Fin 2) 1 ζ
  have hs₀_mem : s₀ ∈ imprimitiveGroupG ℂ (Fin 2) 1 m :=
    mem_imprimitiveGroupG_iff.mpr ⟨1, Equiv.swap 0 1, by simp,
      by ext v k; fin_cases k <;> simp [s₀]⟩
  have ht₀_mem : t₀ ∈ imprimitiveGroupG ℂ (Fin 2) 1 m := by
    let u : Fin 2 → rootsOfUnity (1 * m) ℂ := fun i ↦ if i = 0 then ξ else ξ⁻¹
    refine mem_imprimitiveGroupG_iff.mpr ⟨u, Equiv.swap 0 1, ?_, ?_⟩
    · rw [Fin.prod_univ_two, pow_one]; exact mul_inv_cancel ζ
    · ext v k; fin_cases k <;> simp [t₀, u, ξ]
  let s : imprimitiveGroupG ℂ (Fin 2) 1 m := ⟨s₀, hs₀_mem⟩
  let t : imprimitiveGroupG ℂ (Fin 2) 1 m := ⟨t₀, ht₀_mem⟩
  have hs_sq : s * s = 1 := Subtype.ext <| by ext v k; fin_cases k <;> simp [s, s₀]
  have ht_sq : t * t = 1 := Subtype.ext <| by ext v k; fin_cases k <;> simp [t, t₀]
  have hs1 : s ≠ 1 := fun h ↦ by
    have hv := congr_fun (LinearEquiv.congr_fun (congrArg Subtype.val h) (Pi.single 0 1)) 1
    simp [s, s₀] at hv
  have ht1 : t ≠ 1 := fun h ↦ by
    have hv := congr_fun (LinearEquiv.congr_fun (congrArg Subtype.val h) (Pi.single 0 1)) 1
    simp [t, t₀] at hv
  have hts_pow : ∀ (k : ℕ) (v : Fin 2 → ℂ),
      (((t * s) ^ k).1 v 0 = (ζ : ℂ) ^ k * v 0) ∧
        (((t * s) ^ k).1 v 1 = ((ζ⁻¹ : ℂˣ) : ℂ) ^ k * v 1) := fun k ↦ by
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ']
      have hts_app : ∀ w : Fin 2 → ℂ,
          (t * s).1 w 0 = (ζ : ℂ) * w 0 ∧ (t * s).1 w 1 = ((ζ⁻¹ : ℂˣ) : ℂ) * w 1 :=
        fun w ↦ ⟨by simp [t, s, t₀, s₀], by simp [t, s, t₀, s₀]⟩
      obtain ⟨h0, h1⟩ := ih v; obtain ⟨ha0, ha1⟩ := hts_app (((t * s) ^ k).1 v)
      exact ⟨by rw [Subgroup.coe_mul, mul_apply_eq_comp, ha0, h0, pow_succ']; ring,
        by rw [Subgroup.coe_mul, mul_apply_eq_comp, ha1, h1, pow_succ']; ring⟩
  have hpow_m : (t * s) ^ m = 1 := Subtype.ext <| LinearEquiv.ext fun v ↦ funext fun k ↦ by
    have hζm : (ζ : ℂ) ^ m = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hprim.pow_eq_one
    have hζinvm : ((ζ⁻¹ : ℂˣ) : ℂ) ^ m = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow, hζm, inv_one]
    fin_cases k
    · change ((t * s) ^ m).1 v 0 = v 0; rw [(hts_pow m v).1, hζm, one_mul]
    · change ((t * s) ^ m).1 v 1 = v 1; rw [(hts_pow m v).2, hζinvm, one_mul]
  have hord : orderOf (t * s) = m := (orderOf_eq_iff hm).mpr ⟨hpow_m, fun k hk_lt hk_pos hk1 ↦ by
    have hv := congr_fun (LinearEquiv.congr_fun (congrArg Subtype.val hk1) (Pi.single 0 1)) 0
    rw [(hts_pow k _).1, Pi.single_eq_same, mul_one] at hv
    have hv' : (ζ : ℂ) ^ k = 1 := by simpa using hv
    have hζk : ζ ^ k = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hv')
    exact not_le_of_gt hk_lt (Nat.le_of_dvd hk_pos (hprim.dvd_of_pow_eq_one k hζk))⟩
  let φ : DihedralGroup m →* imprimitiveGroupG ℂ (Fin 2) 1 m :=
    TauCeti.dihedralHom ht_sq hs_sq hpow_m
  have hφ_inj : Function.Injective φ := TauCeti.dihedralHom_injective ht_sq hs_sq ht1 hs1 hord
  let eFin := (imprimitiveGroupGMulEquiv 1 m 2).toEquiv
  have hcard_eq : Fintype.card (DihedralGroup m) =
      Fintype.card (imprimitiveWreathSubgroup 1 m 2) := by
    rw [DihedralGroup.card, card_imprimitiveWreathSubgroup 1 m (by decide : 0 < 2), one_mul,
      show m ^ 2 * (2 : ℕ).factorial = (2 * m) * m by ring, Nat.mul_div_cancel _ hm]
  have he_bij : Function.Bijective (eFin ∘ φ) :=
    (Fintype.bijective_iff_injective_and_card (eFin ∘ φ)).mpr ⟨eFin.injective.comp hφ_inj, hcard_eq⟩
  exact MulEquiv.ofBijective φ ⟨hφ_inj, fun g ↦
    let ⟨x, hx⟩ := he_bij.2 (eFin g); ⟨x, eFin.injective hx⟩⟩

/-- Wreath-subgroup dihedral specialization (`Arxiv.tex` line 108): for `[NeZero m]`,
`DihedralGroup m ≃* imprimitiveWreathSubgroup 1 m 2`. -/
noncomputable def dihedralGroupMulEquivImprimitiveWreath (m : ℕ) [NeZero m] :
    DihedralGroup m ≃* imprimitiveWreathSubgroup 1 m 2 :=
  (dihedralGroupMulEquivImprimitiveGroupG m).trans
    (@imprimitiveGroupGMulEquiv 1 m 2 ⟨by rw [one_mul]; exact NeZero.ne m⟩)

/-- Klein four-group specialization (`Arxiv.tex` line 109): $G(2, 2, 2)$ is a Klein four-group. -/
theorem isKleinFour_imprimitiveGroupG_two_two_two :
    IsKleinFour (imprimitiveGroupG ℂ (Fin 2) 1 2) :=
  (dihedralGroupMulEquivImprimitiveGroupG 2).isKleinFour

/-- Klein four-group specialization on `imprimitiveWreathSubgroup 1 2 2` (`Arxiv.tex` line 109). -/
instance instIsKleinFourImprimitiveWreathTwoTwoTwo :
    IsKleinFour (imprimitiveWreathSubgroup 1 2 2) := by
  have := isKleinFour_imprimitiveGroupG_two_two_two
  exact (imprimitiveGroupGMulEquiv 1 2 2).isKleinFour

/-- Klein four-group specialization on `evenSignSubgroup 2` (`Arxiv.tex` line 109). -/
instance instIsKleinFourEvenSignSubgroupTwo : IsKleinFour (evenSignSubgroup 2) := by
  have := isKleinFour_imprimitiveGroupG_two_two_two
  exact (imprimitiveGroupGTwoTwoMulEquivEvenSign 2).isKleinFour

end ClassicalSpecializationsAndOrder

section EvenSignWitness

/-- Positive and negative membership witnesses for `evenSignSubgroup 3`: flipping two signs lies in
`evenSignSubgroup 3`, whereas flipping one sign does not. -/
theorem evenSignSubgroup_three_witness :
    (⟨1, fun k ↦ k == 0 || k == 1⟩ : SignedPerm 3) ∈ evenSignSubgroup 3 ∧
      (⟨1, fun k ↦ k == 0⟩ : SignedPerm 3) ∉ evenSignSubgroup 3 := by
  rw [mem_evenSignSubgroup_iff, mem_evenSignSubgroup_iff]
  decide


end EvenSignWitness

end Papers.arxiv_2510_03580
