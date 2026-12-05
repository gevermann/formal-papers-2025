module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Daniel Alabi, Lav R.
   Varshney, "Scalable Multiterminal Key Agreement via Error-Correcting Codes", arXiv:2512.18025
   (v1), https://arxiv.org/abs/2512.18025v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18025.ConverseAndCapacity
public import PaperLib.RingTheory.MvPolynomial.CombinatorialNullstellensatz
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# MDS Code Secret Key Agreement Achievability (Theorem 2 & Eq. (6))

This module proves the achievability direction of Theorem 2 (`main.tex:285–359`) for every
`(n, k)` MDS linear code `C : TauCeti.LinearCode F V` over a finite field `F` with
`2 ≤ Fintype.card V`, establishing exact secret-key capacity equality and Chan et al. MMI
duality (Eq. (6)):

* `isAchievableSKARate_of_oneShot`: asymptotic rate-scaling lemma turning any `0`-error,
  `0`-secrecy-gap `L`-block operational SKA protocol (`1 ≤ L`) into an achievable SKA rate
  `Real.log proto.keyCard / L`.
* `isAchievableSKARate_linearCodeSourcePMF_of_isMDS`: achievability of
  `((n - k : ℝ) / (n - 1 : ℝ)) * Real.log |F|` via singleton information-set recovery (`k = 1`),
  cyclic block-MDS polynomial decoding + Combinatorial Nullstellensatz (`2 ≤ k ≤ n - 1`), and
  zero rate (`k = n`).
* `theorem2_mds_secretKeyCapacity_eq`, `eq6_mds_secretKeyCapacity_eq_chanMMI`: exact capacity
  formula and equality with `chanMMI`.

## Main declarations

* `Papers.arxiv_2512_18025.isAchievableSKARate_of_oneShot`: superblock protocol rate scaling.
* `Papers.arxiv_2512_18025.isAchievableSKARate_linearCodeSourcePMF_of_isMDS`: MDS achievability.
* `Papers.arxiv_2512_18025.theorem2_mds_secretKeyCapacity_eq`: Theorem 2 exact capacity.
* `Papers.arxiv_2512_18025.eq6_mds_secretKeyCapacity_eq_chanMMI`: Eq. (6) MDS duality.

## Source correspondence

* `main.tex` (`arXiv:2512.18025v1`):
  - Sec. 4, Theorem 2 (`main.tex:285–359`): `theorem2_mds_secretKeyCapacity_eq`.
  - Sec. 4, Eq. (6) (`main.tex:328–330`): `eq6_mds_secretKeyCapacity_eq_chanMMI`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix Polynomial
open Filter Topology InformationTheory

namespace Papers.arxiv_2512_18025

/-! ### 1. Superblock Protocol Rate Scaling (`isAchievableSKARate_of_oneShot`) -/

section SuperblockProtocol

private lemma pmf_pi_map {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (g : ∀ i, α i → β i) :
    (PMF.pi p).map (fun x i ↦ g i (x i)) = PMF.pi fun i ↦ (p i).map (g i) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  simp_rw [PMF.map_apply, tsum_fintype, Fintype.prod_sum, PMF.pi_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hy : y = fun i ↦ g i (x i)
  · subst hy
    simp
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : ι, y i ≠ g i (x i) := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

private lemma pmf_pi_map_sum_left {κ₁ κ₂ τ γ : Type*} [Fintype κ₁] [Finite κ₂] [Fintype τ]
    [Finite γ] (p : PMF γ) (e : κ₁ ⊕ κ₂ ≃ τ) :
    (PMF.pi (fun _ : τ ↦ p)).map (fun z k ↦ z (e (Sum.inl k))) = PMF.pi fun _ : κ₁ ↦ p := by
  classical
  let _ := Fintype.ofFinite κ₂
  let _ := Fintype.ofFinite γ
  let eFun : (τ → γ) ≃ (κ₁ → γ) × (κ₂ → γ) :=
    { toFun z := (fun k ↦ z (e (Sum.inl k)), fun k ↦ z (e (Sum.inr k)))
      invFun p' t := Sum.elim p'.1 p'.2 (e.symm t)
      left_inv z := funext fun t ↦ by
        rcases h : e.symm t with k | k
        · simp [show t = e (Sum.inl k) from (Equiv.symm_apply_eq e).mp h]
        · simp [show t = e (Sum.inr k) from (Equiv.symm_apply_eq e).mp h]
      right_inv p' := Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ by simp) }
  have hpi : ∀ (y : κ₁ → γ) (w : κ₂ → γ),
      PMF.pi (fun _ : τ ↦ p) (eFun.symm (y, w)) =
        (∏ k : κ₁, p (y k)) * ∏ k : κ₂, p (w k) := fun y w ↦ by
    rw [PMF.pi_apply,
      ← Fintype.prod_equiv e (fun s ↦ p (eFun.symm (y, w) (e s)))
        (fun t ↦ p (eFun.symm (y, w) t)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    simp [eFun]
  have hsum_w : (∑ w : κ₂ → γ, ∏ k : κ₂, p (w k)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [← p.tsum_coe, tsum_fintype]
  ext y
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype, ← Fintype.sum_equiv eFun.symm _ _
      (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hf : ∀ (y' : κ₁ → γ) (w : κ₂ → γ),
      (fun k ↦ eFun.symm (y', w) (e (Sum.inl k))) = y' :=
    fun y' w ↦ congrArg Prod.fst (eFun.apply_symm_apply (y', w))
  simp_rw [hf, hpi]
  rw [Finset.sum_eq_single y]
  · simp [← Finset.mul_sum, hsum_w]
  · intro y' _ hy'
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy'.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ y))

private lemma pmf_prod_map {α β γ δ : Type*} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  ext ⟨c, d⟩
  rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b ↦ by by_cases hfc : c = f a <;> by_cases hgd : d = g b <;> simp [hfc, hgd]

private lemma pmf_pi_prod_eq {ι : Type*} [Fintype ι] {A B : ι → Type*}
    (p : ∀ i, PMF (A i)) (q : ∀ i, PMF (B i)) :
    ((PMF.pi p).prod (PMF.pi q)).map (fun z i ↦ (z.1 i, z.2 i)) =
      PMF.pi fun i ↦ (p i).prod (q i) := by
  classical
  let e : ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) :=
    { toFun z i := (z.1 i, z.2 i)
      invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv _ := rfl
      right_inv _ := rfl }
  ext w
  rw [PMF.map_apply, tsum_eq_single (e.symm w)]
  · have hwe : w = fun i ↦ ((e.symm w).1 i, (e.symm w).2 i) := (e.apply_symm_apply w).symm
    split_ifs with h
    · rw [PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Finset.prod_mul_distrib]; rfl
    · exact absurd hwe h
  · intro z hz; split_ifs with h
    · exact absurd (e.symm_apply_apply z ▸ congrArg e.symm h).symm hz
    · rfl

private lemma pmf_pi_curry_prod {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {γ : Type*}
    (p : PMF γ) :
    (PMF.pi (fun _ : κ₁ × κ₂ ↦ p)).map (fun f i j ↦ f (i, j)) =
      PMF.pi fun _ : κ₁ ↦ PMF.pi fun _ : κ₂ ↦ p := by
  classical
  let e : (κ₁ × κ₂ → γ) ≃ (κ₁ → κ₂ → γ) := Equiv.curry κ₁ κ₂ γ
  ext g
  rw [PMF.map_apply, tsum_eq_single (e.symm g)]
  · have hge : g = fun i j ↦ e.symm g (i, j) := (e.apply_symm_apply g).symm
    split_ifs with h
    · rw [PMF.pi_apply, PMF.pi_apply]
      simp_rw [PMF.pi_apply, Fintype.prod_prod_type]; rfl
    · exact absurd hge h
  · intro f hf; split_ifs with h
    · exact absurd (e.symm_apply_apply f ▸ congrArg e.symm h).symm hf
    · rfl

private lemma pmf_pi_flip {ι κ : Type*} [Fintype ι] [Fintype κ] {γ : ι → Type*}
    (p : ∀ i, PMF (γ i)) :
    (PMF.pi fun i : ι ↦ PMF.pi fun _ : κ ↦ p i).map (fun f k i ↦ f i k) =
      PMF.pi fun _ : κ ↦ PMF.pi p := by
  classical
  let e : (∀ i : ι, κ → γ i) ≃ (κ → ∀ i : ι, γ i) := Equiv.piComm fun i _ ↦ γ i
  ext g
  rw [PMF.map_apply, tsum_eq_single (e.symm g)]
  · have hge : g = fun k i ↦ e.symm g i k := (e.apply_symm_apply g).symm
    split_ifs with h
    · rw [PMF.pi_apply, PMF.pi_apply]
      simp_rw [PMF.pi_apply]; rw [Finset.prod_comm]; rfl
    · exact absurd hge h
  · intro f hf; split_ifs with h
    · exact absurd (e.symm_apply_apply f ▸ congrArg e.symm h).symm hf
    · rfl

private lemma pmfCondEntropyReal_map_prodMap_of_injective {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (p : PMF (X × Y)) {f : X → X'} {g : Y → Y'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    pmfCondEntropyReal (p.map (Prod.map f g)) = pmfCondEntropyReal p := by
  rw [pmfCondEntropyReal_def, pmfCondEntropyReal_def,
    pmfShannonEntropyReal_map_of_injective p (hf.prodMap hg),
    PMF.map_comp, show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd from rfl, ← PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective (p.map Prod.snd) hg]

private lemma pmfCondEntropyReal_pi_unzip {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ℕ) (r : PMF (X × Y)) :
    pmfCondEntropyReal
        ((PMF.pi (fun _ : Fin q ↦ r)).map fun f ↦ (fun b ↦ (f b).1, fun b ↦ (f b).2)) =
      (q : ℝ) * pmfCondEntropyReal r := by
  let unzip : (Fin q → X × Y) → (Fin q → X) × (Fin q → Y) :=
    fun f ↦ (fun b ↦ (f b).1, fun b ↦ (f b).2)
  have hinj : Function.Injective unzip := fun f g h ↦ funext fun b ↦
    Prod.ext (congrFun (congrArg Prod.fst h) b) (congrFun (congrArg Prod.snd h) b)
  have hjoint : pmfShannonEntropyReal ((PMF.pi fun _ : Fin q ↦ r).map unzip) =
      (q : ℝ) * pmfShannonEntropyReal r := by
    rw [pmfShannonEntropyReal_map_of_injective _ hinj, pmfShannonEntropyReal_pi_const]
  have hsnd : ((PMF.pi fun _ : Fin q ↦ r).map unzip).map Prod.snd =
      PMF.pi fun _ : Fin q ↦ r.map Prod.snd := by
    rw [PMF.map_comp]
    exact pmf_pi_map (fun _ : Fin q ↦ r) (fun _ ↦ Prod.snd)
  rw [pmfCondEntropyReal_def, hjoint, hsnd, pmfShannonEntropyReal_pi_const,
    pmfCondEntropyReal_def]
  ring

private def repeatProtocol {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    {L m : ℕ} (proto : SKAProtocol V α L) (q : ℕ) (hq : q * L ≤ m) :
    SKAProtocol V α m :=
  let blockEmb : Fin q × Fin L ↪ Fin m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hq)
  let eU (i : V) : (Fin q → Fin (proto.uCard i)) ≃
      Fin (Fintype.card (Fin q → Fin (proto.uCard i))) :=
    Fintype.equivFin _
  let eK : (Fin q → Fin proto.keyCard) ≃ Fin (Fintype.card (Fin q → Fin proto.keyCard)) :=
    Fintype.equivFin _
  { uCard i := Fintype.card (Fin q → Fin (proto.uCard i))
    randPMF i := (PMF.pi (fun _ : Fin q ↦ proto.randPMF i)).map (eU i)
    rounds := q * proto.rounds
    msgCard t := proto.msgCard (finProdFinEquiv.symm t).2
    speaker t := proto.speaker (finProdFinEquiv.symm t).2
    msgFn t z_i u_i prior :=
      let br := finProdFinEquiv.symm t
      let b : Fin q := br.1
      let r : Fin proto.rounds := br.2
      have ht_eq : t = finProdFinEquiv (b, r) := (finProdFinEquiv.apply_symm_apply t).symm
      proto.msgFn r
        (fun l ↦ z_i (blockEmb (b, l)))
        ((eU (proto.speaker r)).symm u_i b)
        (fun s ↦
          let s' : Fin proto.rounds := ⟨s.val, s.isLt.trans r.isLt⟩
          let ts : Fin (q * proto.rounds) := finProdFinEquiv (b, s')
          have hts_lt : ts.val < t.val := by
            have h1 : ts.val = s.val + proto.rounds * b.val := by simp [ts, s']
            have h2 : t.val = r.val + proto.rounds * b.val := by
              conv_lhs => rw [ht_eq]
              simp
            omega
          have hcard : proto.msgCard (finProdFinEquiv.symm ⟨ts.val, hts_lt.trans t.isLt⟩).2 =
              proto.msgCard s' := by
            have hts_eq : (⟨ts.val, hts_lt.trans t.isLt⟩ : Fin (q * proto.rounds)) =
                finProdFinEquiv (b, s') := Fin.ext rfl
            rw [hts_eq, finProdFinEquiv.symm_apply_apply]
          Fin.cast hcard (prior ⟨ts.val, hts_lt⟩))
    keyCard := Fintype.card (Fin q → Fin proto.keyCard)
    keyFn z u := eK fun b ↦
      proto.keyFn (fun l ↦ z (blockEmb (b, l))) (fun i ↦ (eU i).symm (u i) b)
    dec i z_i u_i tr := eK fun b ↦
      proto.dec i (fun l ↦ z_i (blockEmb (b, l))) ((eU i).symm u_i b)
        (fun r ↦
          let br := finProdFinEquiv (b, r)
          have hcard : proto.msgCard (finProdFinEquiv.symm br).2 = proto.msgCard r := by
            rw [finProdFinEquiv.symm_apply_apply]
          Fin.cast hcard (tr br)) }

private lemma repeatProtocol_roundMsg_val_eq {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {L m : ℕ} (proto : SKAProtocol V α L) (q : ℕ) (hq : q * L ≤ m)
    (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin ((repeatProtocol proto q hq).uCard i)) :
    ∀ (t : ℕ) (ht : t < q * proto.rounds),
      let br := finProdFinEquiv.symm ⟨t, ht⟩
      let blockEmb : Fin q × Fin L ↪ Fin m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hq)
      let eU (i : V) : (Fin q → Fin (proto.uCard i)) ≃
          Fin (Fintype.card (Fin q → Fin (proto.uCard i))) := Fintype.equivFin _
      ((repeatProtocol proto q hq).roundMsg z u t ht).val =
        (proto.roundMsg (fun l ↦ z (blockEmb (br.1, l))) (fun i ↦ (eU i).symm (u i) br.1)
          br.2.val br.2.isLt).val := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    dsimp only
    let br := finProdFinEquiv.symm ⟨t, ht⟩
    let b := br.1
    let r := br.2
    let blockEmb : Fin q × Fin L ↪ Fin m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hq)
    let eU (i : V) : (Fin q → Fin (proto.uCard i)) ≃
        Fin (Fintype.card (Fin q → Fin (proto.uCard i))) := Fintype.equivFin _
    have ht_eq : (⟨t, ht⟩ : Fin (q * proto.rounds)) = finProdFinEquiv (b, r) :=
      (finProdFinEquiv.apply_symm_apply ⟨t, ht⟩).symm
    have hlhs := SKAProtocol.roundMsg_eq (repeatProtocol proto q hq) z u t ht
    have hrhs := SKAProtocol.roundMsg_eq proto (fun l ↦ z (blockEmb (b, l)))
      (fun i ↦ (eU i).symm (u i) b) r.val r.isLt
    rw [hlhs, hrhs]
    refine congrArg Fin.val (congrArg (proto.msgFn r
      (fun l ↦ z (blockEmb (b, l)) (proto.speaker r))
      ((eU (proto.speaker r)).symm (u (proto.speaker r)) b)) (funext fun s ↦ Fin.ext ?_))
    let s' : Fin proto.rounds := ⟨s.val, s.isLt.trans r.isLt⟩
    let ts : Fin (q * proto.rounds) := finProdFinEquiv (b, s')
    have hts_lt : ts.val < t := by
      have h1 : ts.val = s.val + proto.rounds * b.val := by simp [ts, s']
      have h2 : t = r.val + proto.rounds * b.val := by
        simpa [b, r] using congrArg Fin.val ht_eq
      have hs_lt : s.val < r.val := s.isLt
      omega
    have hih := ih ts.val hts_lt (hts_lt.trans ht)
    dsimp only [Fin.val_cast] at hih ⊢
    change ((repeatProtocol proto q hq).roundMsg z u ts.val (hts_lt.trans ht)).val = _
    rw [hih]
    have hbr : finProdFinEquiv.symm ⟨ts.val, hts_lt.trans ht⟩ = (b, s') := by
      have hts_eq : (⟨ts.val, hts_lt.trans ht⟩ : Fin (q * proto.rounds)) =
          finProdFinEquiv (b, s') := Fin.ext rfl
      rw [hts_eq, finProdFinEquiv.symm_apply_apply]
    exact congrArg (fun p : Fin q × Fin proto.rounds ↦
      (proto.roundMsg (fun l ↦ z (blockEmb (p.1, l))) (fun i ↦ (eU i).symm (u i) p.1)
        p.2.val p.2.isLt).val) hbr

private lemma repeatProtocol_transcript_eq {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {L m : ℕ} (proto : SKAProtocol V α L) (q : ℕ) (hq : q * L ≤ m)
    (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin ((repeatProtocol proto q hq).uCard i))
    (b : Fin q) (r : Fin proto.rounds) :
    let blockEmb : Fin q × Fin L ↪ Fin m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hq)
    let eU (i : V) : (Fin q → Fin (proto.uCard i)) ≃
        Fin (Fintype.card (Fin q → Fin (proto.uCard i))) := Fintype.equivFin _
    have hcard : (repeatProtocol proto q hq).msgCard (finProdFinEquiv (b, r)) =
        proto.msgCard r := by
      change proto.msgCard (finProdFinEquiv.symm (finProdFinEquiv (b, r))).2 = proto.msgCard r
      rw [finProdFinEquiv.symm_apply_apply]
    Fin.cast hcard ((repeatProtocol proto q hq).transcript z u (finProdFinEquiv (b, r))) =
      proto.transcript (fun l ↦ z (blockEmb (b, l))) (fun i ↦ (eU i).symm (u i) b) r := by
  intro blockEmb eU hcard
  let tr : Fin (repeatProtocol proto q hq).rounds := finProdFinEquiv (b, r)
  have hL := congrFun (SKAProtocol.transcript_def (repeatProtocol proto q hq) z u) tr
  have hR := congrFun (SKAProtocol.transcript_def proto
    (fun l ↦ z (blockEmb (b, l))) (fun i ↦ (eU i).symm (u i) b)) r
  apply Fin.ext
  rw [Fin.val_cast, hL, hR]
  rw [repeatProtocol_roundMsg_val_eq proto q hq z u tr.val tr.isLt]
  exact congrArg (fun p : Fin q × Fin proto.rounds ↦
    (proto.roundMsg (fun l ↦ z (blockEmb (p.1, l))) (fun i ↦ (eU i).symm (u i) p.1)
      p.2.val p.2.isLt).val) (finProdFinEquiv.symm_apply_apply (b, r))

private lemma repeatProtocol_recoverErrorProb_eq_zero {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {L m : ℕ} (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α L)
    (q : ℕ) (hq : q * L ≤ m) {i : V} (herr : proto.recoverErrorProb P i = 0) :
    (repeatProtocol proto q hq).recoverErrorProb P i = 0 := by
  classical
  let R := repeatProtocol proto q hq
  let blockEmb : Fin q × Fin L ↪ Fin m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hq)
  let eU (j : V) : (Fin q → Fin (proto.uCard j)) ≃
      Fin (Fintype.card (Fin q → Fin (proto.uCard j))) := Fintype.equivFin _
  rw [SKAProtocol.recoverErrorProb_eq_sum]
  refine Finset.sum_eq_zero fun ⟨z, u⟩ _ ↦ ?_
  by_cases hsamp : R.samplePMF P (z, u) = 0
  · rw [hsamp, ENNReal.toReal_zero, ite_self]
  · suffices hkd : (repeatProtocol proto q hq).keyFn z u =
        (repeatProtocol proto q hq).dec i (fun k ↦ z k i) (u i)
          ((repeatProtocol proto q hq).transcript z u) by
      simp [hkd]
    have hblocks : ∀ b : Fin q,
        proto.keyFn (fun l ↦ z (blockEmb (b, l))) (fun j ↦ (eU j).symm (u j) b) =
          proto.dec i (fun l ↦ z (blockEmb (b, l)) i) ((eU i).symm (u i) b)
            (proto.transcript (fun l ↦ z (blockEmb (b, l)))
              (fun j ↦ (eU j).symm (u j) b)) := by
      intro b
      let zb : Fin L → ∀ j : V, α j := fun l ↦ z (blockEmb (b, l))
      let ub : ∀ j : V, Fin (proto.uCard j) := fun j ↦ (eU j).symm (u j) b
      have hsub : proto.samplePMF P (zb, ub) ≠ 0 := by
        rw [SKAProtocol.samplePMF_apply] at hsamp ⊢
        rw [mul_eq_zero, not_or] at hsamp
        rw [ne_eq, mul_eq_zero, not_or]
        refine ⟨?_, ?_⟩
        · have hz0 := hsamp.1
          rw [PMF.pi_apply, Finset.prod_eq_zero_iff] at hz0
          rw [PMF.pi_apply, Finset.prod_eq_zero_iff]
          rintro ⟨l, _, hl⟩
          exact hz0 ⟨blockEmb (b, l), Finset.mem_univ _, hl⟩
        · have hu0 := hsamp.2
          rw [PMF.pi_apply, Finset.prod_eq_zero_iff] at hu0
          rw [PMF.pi_apply, Finset.prod_eq_zero_iff]
          rintro ⟨j, _, hj⟩
          apply hu0
          refine ⟨j, Finset.mem_univ j, ?_⟩
          let x : Fin (Fintype.card (Fin q → Fin (proto.uCard j))) := ⟨(u j).val, (u j).isLt⟩
          have hrand : (repeatProtocol proto q hq).randPMF j (u j) =
              ((PMF.pi fun _ : Fin q ↦ proto.randPMF j).map (eU j)) x := rfl
          rw [hrand, PMF.map_apply, tsum_eq_single ((eU j).symm x)]
          · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ b) hj
          · intro y hy
            split_ifs with heq
            · exact absurd ((eU j).symm_apply_apply y ▸ congrArg (eU j).symm heq).symm hy
            · rfl
      rw [SKAProtocol.recoverErrorProb_eq_sum] at herr
      have hterm : (if proto.keyFn zb ub ≠
            proto.dec i (fun l ↦ zb l i) (ub i) (proto.transcript zb ub) then
          (proto.samplePMF P (zb, ub)).toReal else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]).mp herr (zb, ub)
          (Finset.mem_univ _)
      have hreal : (proto.samplePMF P (zb, ub)).toReal ≠ 0 := by
        rw [ENNReal.toReal_ne_zero]
        exact ⟨hsub, (proto.samplePMF P).apply_ne_top _⟩
      by_contra hne
      split_ifs at hterm with hne'
      · exact hreal hterm
      · exact False.elim (hne' hne)
    change Fintype.equivFin (Fin q → Fin proto.keyCard) (fun b ↦ _) =
      Fintype.equivFin (Fin q → Fin proto.keyCard) (fun b ↦ _)
    congr 1
    funext b
    rw [hblocks b]
    congr 1
    funext r
    exact (repeatProtocol_transcript_eq proto q hq z u b r).symm

private lemma repeatProtocol_secrecyGap_eq_zero {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {L m : ℕ} (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α L)
    (q : ℕ) (hq : q * L ≤ m) (hsec : proto.secrecyGap P = 0) :
    (repeatProtocol proto q hq).secrecyGap P = 0 := by
  classical
  let R := repeatProtocol proto q hq
  let blockEmb : Fin q × Fin L ↪ Fin m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hq)
  let eU (i : V) : (Fin q → Fin (proto.uCard i)) ≃
      Fin (Fintype.card (Fin q → Fin (proto.uCard i))) := Fintype.equivFin _
  let eK : (Fin q → Fin proto.keyCard) ≃ Fin R.keyCard := Fintype.equivFin _
  let eTr : (Fin q → ∀ r : Fin proto.rounds, Fin (proto.msgCard r)) ≃
      (∀ t : Fin R.rounds, Fin (R.msgCard t)) :=
    { toFun f t := Fin.cast (by simp [R, repeatProtocol]) (f (finProdFinEquiv.symm t).1
        (finProdFinEquiv.symm t).2)
      invFun g b r := Fin.cast (by
        change proto.msgCard (finProdFinEquiv.symm (finProdFinEquiv (b, r))).2 = proto.msgCard r
        rw [finProdFinEquiv.symm_apply_apply]) (g (finProdFinEquiv (b, r)))
      left_inv f := funext fun b ↦ funext fun r ↦ by
        apply Fin.ext
        simp only [Fin.val_cast]
        exact congrArg (fun p : Fin q × Fin proto.rounds ↦ (f p.1 p.2).val)
          (finProdFinEquiv.symm_apply_apply (b, r))
      right_inv g := funext fun t ↦ by
        apply Fin.ext
        dsimp only [Fin.val_cast]
        have h1 : finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2) = t :=
          finProdFinEquiv.apply_symm_apply t
        change ((g (finProdFinEquiv ((finProdFinEquiv.symm t).1,
          (finProdFinEquiv.symm t).2))).val) = (g t).val
        rw [h1] }
  let blockSplit :
      ((Fin m → ∀ i : V, α i) × (∀ i : V, Fin (R.uCard i))) →
        (Fin q → (Fin L → ∀ i : V, α i) × (∀ i : V, Fin (proto.uCard i))) :=
    fun ω b ↦ (fun l ↦ ω.1 (blockEmb (b, l)), fun i ↦ (eU i).symm (ω.2 i) b)
  have hsamp_eq : (R.samplePMF P).map blockSplit = PMF.pi fun _ : Fin q ↦ proto.samplePMF P := by
    let eM : (Fin q × Fin L) ⊕ Fin (m - q * L) ≃ Fin m :=
      (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hq)))
    have heM : ∀ p : Fin q × Fin L, eM (Sum.inl p) = blockEmb p := fun _ ↦ Fin.ext rfl
    have hz_dist : (PMF.pi (fun _ : Fin m ↦ P)).map (fun z b l ↦ z (blockEmb (b, l))) =
        PMF.pi fun _ : Fin q ↦ PMF.pi fun _ : Fin L ↦ P := by
      have h1 : (fun (z : Fin m → ∀ i, α i) (b : Fin q) (l : Fin L) ↦ z (blockEmb (b, l))) =
          (fun f b l ↦ f (b, l)) ∘ (fun z (p : Fin q × Fin L) ↦ z (eM (Sum.inl p))) := by
        ext z b l; simp [heM]
      rw [h1, ← PMF.map_comp, pmf_pi_map_sum_left P eM, pmf_pi_curry_prod]
    have hu_dist : (PMF.pi R.randPMF).map (fun u b i ↦ (eU i).symm (u i) b) =
        PMF.pi fun _ : Fin q ↦ PMF.pi proto.randPMF := by
      have h1 : (fun (u : ∀ i, Fin (R.uCard i)) (b : Fin q) (i : V) ↦ (eU i).symm (u i) b) =
          (fun f b i ↦ f i b) ∘ (fun u i ↦ (eU i).symm (u i)) := rfl
      have h2 : (PMF.pi R.randPMF).map (fun u i ↦ (eU i).symm (u i)) =
          PMF.pi fun i ↦ PMF.pi fun _ : Fin q ↦ proto.randPMF i := by
        rw [pmf_pi_map R.randPMF (fun i x ↦ (eU i).symm x)]
        refine congrArg PMF.pi (funext fun i ↦ ?_)
        change ((PMF.pi fun _ : Fin q ↦ proto.randPMF i).map (eU i)).map (eU i).symm = _
        rw [PMF.map_comp, show ((eU i).symm ∘ eU i) = id from funext (eU i).symm_apply_apply,
          PMF.map_id]
      rw [h1, ← PMF.map_comp, h2, pmf_pi_flip]
    have hsplit : blockSplit =
        (fun p : (Fin q → Fin L → ∀ i, α i) × (Fin q → ∀ i, Fin (proto.uCard i)) ↦
          fun b ↦ (p.1 b, p.2 b)) ∘
        Prod.map (fun z b l ↦ z (blockEmb (b, l))) (fun u b i ↦ (eU i).symm (u i) b) := rfl
    have hs_prod : R.samplePMF P = (PMF.pi fun _ : Fin m ↦ P).prod (PMF.pi R.randPMF) := by
      ext ⟨z, u⟩; simp [PMF.prod_apply]
    have hp_prod : proto.samplePMF P = (PMF.pi fun _ : Fin L ↦ P).prod (PMF.pi proto.randPMF) := by
      ext ⟨z, u⟩; simp [PMF.prod_apply]
    rw [hs_prod, hsplit, ← PMF.map_comp, pmf_prod_map, hz_dist, hu_dist, pmf_pi_prod_eq]
    simp_rw [hp_prod]
  have hkt_eq : R.keyTranscriptPMF P =
      ((PMF.pi fun _ : Fin q ↦ proto.keyTranscriptPMF P).map
        (fun f ↦ (fun b ↦ (f b).1, fun b ↦ (f b).2))).map (Prod.map eK eTr) := by
    have h1 : (fun ω : (Fin m → ∀ i, α i) × (∀ i, Fin (R.uCard i)) ↦
          (R.keyFn ω.1 ω.2, R.transcript ω.1 ω.2)) =
        (Prod.map eK eTr) ∘ (fun f : Fin q → _ ↦ (fun b ↦ (f b).1, fun b ↦ (f b).2)) ∘
          (fun ω b ↦ (proto.keyFn (ω b).1 (ω b).2, proto.transcript (ω b).1 (ω b).2)) ∘
          blockSplit := by
      refine funext fun ω ↦ Prod.ext rfl (funext fun t ↦ Fin.ext ?_)
      · dsimp only [Function.comp_def, Prod.map, eTr]
        let br := finProdFinEquiv.symm t
        have ht : t = finProdFinEquiv br := (finProdFinEquiv.apply_symm_apply t).symm
        have htr := congrArg Fin.val (repeatProtocol_transcript_eq proto q hq ω.1 ω.2 br.1 br.2)
        simp only [Fin.val_cast] at htr ⊢
        rw [← ht] at htr
        exact htr
    rw [SKAProtocol.keyTranscriptPMF_def, h1, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
      hsamp_eq, pmf_pi_map (fun _ : Fin q ↦ proto.samplePMF P)
        (fun _ ω ↦ (proto.keyFn ω.1 ω.2, proto.transcript ω.1 ω.2))]
    simp only [← SKAProtocol.keyTranscriptPMF_def]
  have hcond : pmfCondEntropyReal (R.keyTranscriptPMF P) =
      (q : ℝ) * pmfCondEntropyReal (proto.keyTranscriptPMF P) := by
    rw [hkt_eq, pmfCondEntropyReal_map_prodMap_of_injective _ eK.injective eTr.injective,
      pmfCondEntropyReal_pi_unzip]
  have hkey_card : (R.keyCard : ℝ) = (proto.keyCard : ℝ) ^ q := by
    change (Fintype.card (Fin q → Fin proto.keyCard) : ℝ) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rw [SKAProtocol.secrecyGap_def, hcond, hkey_card, Real.log_pow, ← mul_sub,
    ← SKAProtocol.secrecyGap_def, hsec, mul_zero]

/-- Any `0`-error, `0`-secrecy-gap `L`-block SKA protocol (`1 ≤ L`) yields an achievable SKA rate
`Real.log proto.keyCard / L` via superblock repetition (`m / L` independent copies). -/
theorem isAchievableSKARate_of_oneShot {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {A : Finset V} {P : PMF (∀ i : V, α i)} {L : ℕ} (hL : 1 ≤ L)
    (proto : SKAProtocol V α L) (hsec : proto.secrecyGap P = 0)
    (herr : ∀ i ∈ A, proto.recoverErrorProb P i = 0) :
    IsAchievableSKARate A P (Real.log (proto.keyCard : ℝ) / (L : ℝ)) := by
  rw [isAchievableSKARate_def]
  let seq : ∀ m : ℕ, SKAProtocol V α m := fun m ↦
    if hm : L ≤ m then repeatProtocol proto (m / L) (Nat.div_mul_le_self m L)
    else SKAProtocol.trivial
  refine ⟨seq, ?_, ?_⟩
  · rw [isValidSKAProtocolFamily_def]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have hzero : ∀ m : ℕ, (m : ℝ)⁻¹ * (seq m).secrecyGap P = 0 := fun m ↦ by
        by_cases hm : L ≤ m
        · simp only [seq, hm, ↓reduceDIte]
          rw [repeatProtocol_secrecyGap_eq_zero P proto (m / L) _ hsec, mul_zero]
        · simp only [seq, hm, ↓reduceDIte, SKAProtocol.trivial_secrecyGap, mul_zero]
      simp [hzero]
    · have hzero : ∀ m : ℕ, (seq m).recoverErrorProb P i = 0 := fun m ↦ by
        by_cases hm : L ≤ m
        · simp only [seq, hm, ↓reduceDIte]
          exact repeatProtocol_recoverErrorProb_eq_zero P proto (m / L) _ (herr i hi)
        · simp only [seq, hm, ↓reduceDIte, SKAProtocol.trivial_recoverErrorProb]
      simp [hzero]
  · have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hq_lim : Tendsto (fun m : ℕ ↦ ((m / L : ℕ) : ℝ) * (m : ℝ)⁻¹) atTop (nhds (L : ℝ)⁻¹) := by
      have hlo : Tendsto (fun m : ℕ ↦ (L : ℝ)⁻¹ - (m : ℝ)⁻¹) atTop (nhds (L : ℝ)⁻¹) := by
        simpa using (tendsto_const_nhds (x := (L : ℝ)⁻¹)).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        have hmod : ((m % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast Nat.mod_lt m hL
        have hdiv : ((m / L : ℕ) : ℝ) * (L : ℝ) + ((m % L : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod m L : (m / L) * L + m % L = m)
        have hlt : (m : ℝ) - (L : ℝ) ≤ ((m / L : ℕ) : ℝ) * (L : ℝ) := by linarith
        calc (L : ℝ)⁻¹ - (m : ℝ)⁻¹
            = ((m : ℝ) - (L : ℝ)) * ((m : ℝ) * (L : ℝ))⁻¹ := by field_simp
          _ ≤ (((m / L : ℕ) : ℝ) * (L : ℝ)) * ((m : ℝ) * (L : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hlt (inv_nonneg.mpr (mul_pos hm_pos hL_pos).le)
          _ = ((m / L : ℕ) : ℝ) * (m : ℝ)⁻¹ := by field_simp
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        have hle : ((m / L : ℕ) : ℝ) * (L : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self m L
        calc ((m / L : ℕ) : ℝ) * (m : ℝ)⁻¹
            = (((m / L : ℕ) : ℝ) * (L : ℝ)) * ((m : ℝ) * (L : ℝ))⁻¹ := by field_simp
          _ ≤ (m : ℝ) * ((m : ℝ) * (L : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (mul_pos hm_pos hL_pos).le)
          _ = (L : ℝ)⁻¹ := by field_simp
    have hev : (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ((seq m).keyCard : ℝ)) =ᶠ[atTop]
        (fun m : ℕ ↦ (((m / L : ℕ) : ℝ) * (m : ℝ)⁻¹) * Real.log (proto.keyCard : ℝ)) := by
      filter_upwards [eventually_ge_atTop L] with m hm
      simp only [seq, hm, ↓reduceDIte]
      have hkc : ((repeatProtocol proto (m / L) (Nat.div_mul_le_self m L)).keyCard : ℝ) =
          (proto.keyCard : ℝ) ^ (m / L) := by
        change (Fintype.card (Fin (m / L) → Fin proto.keyCard) : ℝ) = _
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      rw [hkc, Real.log_pow]
      ring
    simpa [div_eq_inv_mul] using
      (hq_lim.mul_const (Real.log (proto.keyCard : ℝ))).congr' hev.symm

end SuperblockProtocol

/-! ### 2. Finite Field Extensions and MDS Preservation under Scalar Extension -/

section FieldExtensionAndMDS

private def largeExtensionPoly (F : Type*) [Field F] [Fintype F] (N : ℕ) : F[X] :=
  Polynomial.X ^ (Fintype.card F ^ (N + 1)) - Polynomial.X

private abbrev LargeFieldExt (F : Type*) [Field F] [Fintype F] (N : ℕ) :=
  (largeExtensionPoly F N).SplittingField

private lemma largeFieldExt_card_gt (F : Type*) [Field F] [Fintype F] (N : ℕ)
    [Fintype (LargeFieldExt F N)] :
    N < Fintype.card (LargeFieldExt F N) := by
  let Q : ℕ := Fintype.card F ^ (N + 1)
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hN_lt_Q : N < Q := calc
    N < 2 ^ N := Nat.lt_two_pow_self
    _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
    _ ≤ Fintype.card F ^ (N + 1) := Nat.pow_le_pow_left hF2 (N + 1)
  have hQ2 : 2 ≤ Q := calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos N)
    _ ≤ Fintype.card F ^ (N + 1) := Nat.pow_le_pow_left hF2 (N + 1)
  have hdeg : (largeExtensionPoly F N).natDegree = Q := by
    rw [largeExtensionPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow Q
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hQ2
  obtain ⟨p, hp_char, m, hp_prime, hcard_F⟩ := FiniteField.card' (K := F)
  have hp_dvd : p ∣ Q := by
    change p ∣ Fintype.card F ^ (N + 1)
    rw [hcard_F, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero m.pos.ne' (Nat.succ_ne_zero N))
  have hsep : (largeExtensionPoly F N).Separable := galois_poly_separable p Q hp_dvd
  have hsplit : ((largeExtensionPoly F N).map (algebraMap F (LargeFieldExt F N))).Splits :=
    Polynomial.SplittingField.splits (largeExtensionPoly F N)
  have hroot : Fintype.card ((largeExtensionPoly F N).rootSet (LargeFieldExt F N)) = Q := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit, hdeg]
  have hle : Fintype.card ((largeExtensionPoly F N).rootSet (LargeFieldExt F N)) ≤
      Fintype.card (LargeFieldExt F N) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

private lemma one_le_finrank_largeFieldExt (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    1 ≤ Module.finrank F (LargeFieldExt F N) :=
  Module.finrank_pos

private lemma mds_col_det_ne_zero {F E ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [Field E] [Algebra F E] {k : ℕ} {C : TauCeti.LinearCode F ι} (hMDS : TauCeti.IsMDS C)
    {G : Matrix (Fin k) ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hk : k = Module.finrank F C) (idx : Fin k → ι) (hidx : Function.Injective idx) :
    (Matrix.of (fun r c : Fin k ↦ algebraMap F E (G c (idx r)))).det ≠ 0 := by
  classical
  let S : Finset ι := Finset.univ.image idx
  have hS_card : (S : Set ι).ncard = Module.finrank F C := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective Finset.univ hidx,
      Finset.card_univ, Fintype.card_fin, ← hk]
  have h_on : LinearIndepOn F G.col (S : Set ι) :=
    (C.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hMDS.ne_bot hG hli).mp hMDS _ hS_card
  have h_sub_li : LinearIndependent F (fun j : (S : Set ι) ↦ G.col j.1) :=
    h_on.linearIndependent
  let g : Fin k → (S : Set ι) :=
    fun r ↦ ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ hidx (congrArg Subtype.val h)
  have h_col_li : LinearIndependent F (G.submatrix id idx).col := by
    have hcomp : (G.submatrix id idx).col = (fun j : (S : Set ι) ↦ G.col j.1) ∘ g := by
      ext r c; rfl
    rw [hcomp]
    exact h_sub_li.comp g hg_inj
  have h_unit : IsUnit (G.submatrix id idx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_col_iff_isUnit).mp h_col_li)
  have h_ne : (G.submatrix id idx).det ≠ 0 := h_unit.ne_zero
  have h_mat : Matrix.of (fun r c : Fin k ↦ algebraMap F E (G c (idx r))) =
      ((algebraMap F E).mapMatrix (G.submatrix id idx))ᵀ := by
    ext r c; rfl
  rw [h_mat, Matrix.det_transpose, ← RingHom.map_det]
  exact fun h ↦ h_ne ((RingHom.injective (algebraMap F E)) (h.trans (map_zero _).symm))

end FieldExtensionAndMDS

/-! ### 3. Cyclic Block-MDS Decoding Matrix and Combinatorial Nullstellensatz -/

section PolynomialDecodingMatrix

private def otherEquiv {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Fin (n - 1) ≃ {j : Fin n // j ≠ i} :=
  let eCast : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  (finSuccAboveEquiv (eCast.symm i)).trans
    { toFun x := ⟨eCast x.1,
        fun h ↦ x.2 (eCast.injective (h.trans (eCast.apply_symm_apply i).symm))⟩
      invFun y := ⟨eCast.symm y.1, fun h ↦ y.2 (eCast.symm.injective h)⟩
      left_inv _ := Subtype.ext (eCast.symm_apply_apply _)
      right_inv _ := Subtype.ext (eCast.apply_symm_apply _) }

private def cycSub (n k : ℕ) (ℓ : Fin (n - 1)) (r : Fin (k - 1)) : Fin (n - 1) :=
  ⟨(ℓ.val + (n - 1) - r.val) % (n - 1),
    Nat.mod_lt _ (Fin.pos_iff_nonempty.mpr ⟨ℓ⟩)⟩

private lemma cycSub_add_mod {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (ℓ : Fin (n - 1)) (r : Fin (k - 1)) :
    ((cycSub n k ℓ r).val + r.val) % (n - 1) = ℓ.val := by
  have hrm : r.val ≤ n - 1 := by omega
  dsimp only [cycSub]
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (hrm.trans (Nat.le_add_left _ _)),
    Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt]

private lemma cycSub_injective_right {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (ℓ : Fin (n - 1)) : Function.Injective (cycSub n k ℓ) := by
  intro r₁ r₂ h
  have hm : 0 < n - 1 := by omega
  have hval : (ℓ.val + (n - 1) - r₁.val) % (n - 1) =
      (ℓ.val + (n - 1) - r₂.val) % (n - 1) := congrArg Fin.val h
  have hr1 : r₁.val < n - 1 := by omega
  have hr2 : r₂.val < n - 1 := by omega
  have heq : (ℓ.val + (n - 1) - r₁.val + r₁.val + r₂.val) % (n - 1) =
      (ℓ.val + (n - 1) - r₂.val + r₁.val + r₂.val) % (n - 1) := by
    calc (ℓ.val + (n - 1) - r₁.val + r₁.val + r₂.val) % (n - 1)
        = ((ℓ.val + (n - 1) - r₁.val) % (n - 1) + (r₁.val + r₂.val)) % (n - 1) := by
            rw [add_assoc, Nat.mod_add_mod]
      _ = ((ℓ.val + (n - 1) - r₂.val) % (n - 1) + (r₁.val + r₂.val)) % (n - 1) := by rw [hval]
      _ = (ℓ.val + (n - 1) - r₂.val + r₁.val + r₂.val) % (n - 1) := by
            rw [Nat.mod_add_mod, add_assoc]
  have hsum : (ℓ.val + r₂.val) % (n - 1) = (ℓ.val + r₁.val) % (n - 1) := by
    rw [Nat.sub_add_cancel (by omega), add_right_comm (ℓ.val + (n - 1) - r₂.val) r₁.val r₂.val,
      Nat.sub_add_cancel (by omega)] at heq
    simpa [add_right_comm, Nat.add_mod_right] using heq
  have d1 := Nat.div_add_mod (ℓ.val + r₁.val) (n - 1)
  have d2 := Nat.div_add_mod (ℓ.val + r₂.val) (n - 1)
  set q₁ := (ℓ.val + r₁.val) / (n - 1)
  set q₂ := (ℓ.val + r₂.val) / (n - 1)
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | heq' | hlt
    · have hmul : (n - 1) * (q₁ + 1) ≤ (n - 1) * q₂ := Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at hmul
      exfalso; omega
    · exact heq'
    · have hmul : (n - 1) * (q₂ + 1) ≤ (n - 1) * q₁ := Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at hmul
      exfalso; omega
  rw [hq] at d1
  exact Fin.ext (by omega)

private lemma totalDegree_det_le {σ ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι (MvPolynomial σ R)) (rowBound : ι → ℕ)
    (hrow : ∀ i j : ι, (M i j).totalDegree ≤ rowBound i) :
    M.det.totalDegree ≤ ∑ i : ι, rowBound i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun π _ ↦ ?_
  have hsign : ((↑↑(Equiv.Perm.sign π) : MvPolynomial σ R)).totalDegree ≤ 0 := by
    have hC : (↑↑(Equiv.Perm.sign π) : MvPolynomial σ R) =
        MvPolynomial.C (↑↑(Equiv.Perm.sign π) : R) :=
      (map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R) _).symm
    rw [hC, MvPolynomial.totalDegree_C]
  have hprod : (∏ i : ι, Mᵀ (π i) i).totalDegree ≤ ∑ i : ι, rowBound i := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ hrow i (π i)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private def decodePolyMatrix {E : Type*} [CommRing E] {n k : ℕ} (hn : 1 ≤ n)
    (G_E : Matrix (Fin k) (Fin n) E) (i : Fin n) :
    Matrix (Fin k × Fin (n - 1)) (Fin k × Fin (n - 1))
      (MvPolynomial (Fin n × Fin (k - 1) × Fin (n - 1)) E) :=
  Matrix.of fun row col ↦
    let a := row.1
    let ℓ := row.2
    let c := col.1
    let ℓ' := col.2
    if ha : a.val = 0 then
      if ℓ = ℓ' then MvPolynomial.C (G_E c i) else 0
    else
      let r : Fin (k - 1) := ⟨a.val - 1, by omega⟩
      let j : Fin n := (otherEquiv hn i (cycSub n k ℓ r)).1
      MvPolynomial.C (G_E c j) * MvPolynomial.X (j, r, ℓ')

private lemma totalDegree_decodePolyMatrix_det_le {E : Type*} [CommRing E] {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (G_E : Matrix (Fin k) (Fin n) E) (i : Fin n) :
    (decodePolyMatrix hn G_E i).det.totalDegree ≤ (n - 1) * (k - 1) := by
  let rowBound : Fin k × Fin (n - 1) → ℕ := fun p ↦ if p.1.val = 0 then 0 else 1
  refine (totalDegree_det_le (decodePolyMatrix hn G_E i) rowBound fun p q ↦ ?_).trans_eq ?_
  · dsimp only [decodePolyMatrix, Matrix.of_apply, rowBound]
    by_cases ha : p.1.val = 0
    · simp only [ha, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_zero]
    · simp only [ha, ↓reduceIte, ↓reduceDIte]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      by_cases hE : Nontrivial E
      · rw [MvPolynomial.totalDegree_X]
      · rw [not_nontrivial_iff_subsingleton] at hE
        have hzero : (MvPolynomial.X ((otherEquiv hn i (cycSub n k p.2
            ⟨p.1.val - 1, by omega⟩)).1, ⟨p.1.val - 1, by omega⟩, q.2) :
            MvPolynomial (Fin n × Fin (k - 1) × Fin (n - 1)) E) = 0 := Subsingleton.elim _ _
        simp [hzero]
  · rw [Fintype.sum_prod_type]
    have hsplit : ∑ a : Fin k, ∑ _ℓ : Fin (n - 1), (if a.val = 0 then (0 : ℕ) else 1) =
        ∑ a : Fin k, (if a.val = 0 then 0 else n - 1) := by
      refine Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a.val = 0 <;> simp [ha]
    rw [hsplit]
    have hzero_k : (∑ a : Fin k, (if a.val = 0 then 0 else n - 1)) =
        ∑ a ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), (n - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne : a.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase ha (Fin.ext h)
      simp [hne]
    rw [hzero_k, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma decodePolyMatrix_det_ne_zero {E : Type*} [Field E]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) (G_E : Matrix (Fin k) (Fin n) E)
    (hG_E : ∀ (idx : Fin k → Fin n), Function.Injective idx →
      (Matrix.of (fun r c : Fin k ↦ G_E c (idx r))).det ≠ 0)
    (i : Fin n) :
    (decodePolyMatrix (by omega : 1 ≤ n) G_E i).det ≠ 0 := by
  have hn : 1 ≤ n := by omega
  let x₀ : Fin n × Fin (k - 1) × Fin (n - 1) → E := fun p ↦
    if hji : p.1 = i then 0
    else if p.2.2.val = (((otherEquiv hn i).symm ⟨p.1, hji⟩).val + p.2.1.val) % (n - 1) then 1
    else 0
  let idx (ℓ : Fin (n - 1)) (a : Fin k) : Fin n :=
    if ha : a.val = 0 then i else (otherEquiv hn i (cycSub n k ℓ ⟨a.val - 1, by omega⟩)).1
  let block (ℓ : Fin (n - 1)) : Matrix (Fin k) (Fin k) E :=
    Matrix.of fun a c ↦ G_E c (idx ℓ a)
  have heval : (MvPolynomial.eval x₀).mapMatrix (decodePolyMatrix hn G_E i) =
      Matrix.blockDiagonal block := by
    ext ⟨a, ℓ⟩ ⟨c, ℓ'⟩
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, decodePolyMatrix, Matrix.of_apply,
      Matrix.blockDiagonal_apply]
    by_cases ha : a.val = 0
    · simp only [ha, ↓reduceDIte, block, Matrix.of_apply, idx]
      split_ifs with hℓ
      · subst hℓ; simp [MvPolynomial.eval_C]
      · simp
    · simp only [ha, ↓reduceDIte, block, Matrix.of_apply, idx]
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      let r : Fin (k - 1) := ⟨a.val - 1, by omega⟩
      let j : Fin n := (otherEquiv hn i (cycSub n k ℓ r)).1
      have hji : j ≠ i := (otherEquiv hn i (cycSub n k ℓ r)).2
      have hsym : ((otherEquiv hn i).symm ⟨j, hji⟩) = cycSub n k ℓ r := by
        exact (otherEquiv hn i).symm_apply_apply (cycSub n k ℓ r)
      have hx_val : x₀ (j, r, ℓ') = if ℓ = ℓ' then 1 else 0 := by
        dsimp only [x₀]
        simp only [hji, ↓reduceDIte, hsym, cycSub_add_mod hk2 hkn ℓ r]
        by_cases hℓ : ℓ = ℓ'
        · subst hℓ; simp
        · have hne : ℓ'.val ≠ ℓ.val := fun h ↦ hℓ (Fin.ext h.symm)
          simp [hℓ, hne]
      rw [hx_val]
      split_ifs <;> simp
  have hidx_inj : ∀ ℓ : Fin (n - 1), Function.Injective (idx ℓ) := by
    intro ℓ a₁ a₂ h
    by_cases ha1 : a₁.val = 0 <;> by_cases ha2 : a₂.val = 0
    · exact Fin.ext (by omega)
    · dsimp only [idx] at h
      simp only [ha1, ha2, ↓reduceDIte] at h
      exact False.elim ((otherEquiv hn i (cycSub n k ℓ ⟨a₂.val - 1, by omega⟩)).2 h.symm)
    · dsimp only [idx] at h
      simp only [ha1, ha2, ↓reduceDIte] at h
      exact False.elim ((otherEquiv hn i (cycSub n k ℓ ⟨a₁.val - 1, by omega⟩)).2 h)
    · dsimp only [idx] at h
      simp only [ha1, ha2, ↓reduceDIte] at h
      have hsub : cycSub n k ℓ ⟨a₁.val - 1, by omega⟩ =
          cycSub n k ℓ ⟨a₂.val - 1, by omega⟩ :=
        (otherEquiv hn i).injective (Subtype.ext h)
      have hr : (⟨a₁.val - 1, by omega⟩ : Fin (k - 1)) = ⟨a₂.val - 1, by omega⟩ :=
        cycSub_injective_right hk2 hkn ℓ hsub
      have hr' := congrArg Fin.val hr
      simp only at hr'
      exact Fin.ext (by omega)
  have hblock_ne : ∀ ℓ : Fin (n - 1), (block ℓ).det ≠ 0 := fun ℓ ↦
    hG_E (idx ℓ) (hidx_inj ℓ)
  have heval_det : (MvPolynomial.eval x₀) (decodePolyMatrix hn G_E i).det ≠ 0 := by
    rw [RingHom.map_det, heval, Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hblock_ne ℓ
  intro hzero
  rw [hzero, map_zero] at heval_det
  exact heval_det rfl

private lemma exists_simultaneous_decoding_coeffs {E : Type*} [Field E] [Fintype E]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    (hcard : n * (n - 1) * (k - 1) < Fintype.card E)
    (G_E : Matrix (Fin k) (Fin n) E)
    (hG_E : ∀ (idx : Fin k → Fin n), Function.Injective idx →
      (Matrix.of (fun r c : Fin k ↦ G_E c (idx r))).det ≠ 0) :
    ∃ B : Fin n × Fin (k - 1) × Fin (n - 1) → E,
      ∀ i : Fin n, ((MvPolynomial.eval B).mapMatrix
        (decodePolyMatrix (by omega : 1 ≤ n) G_E i)).det ≠ 0 := by
  classical
  have hn : 1 ≤ n := by omega
  let P : MvPolynomial (Fin n × Fin (k - 1) × Fin (n - 1)) E :=
    ∏ i : Fin n, (decodePolyMatrix hn G_E i).det
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      decodePolyMatrix_det_ne_zero hk2 hkn G_E hG_E i
  have hP_deg : P.totalDegree ≤ n * (n - 1) * (k - 1) := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    calc ∑ i : Fin n, (decodePolyMatrix hn G_E i).det.totalDegree
        ≤ ∑ _i : Fin n, (n - 1) * (k - 1) :=
          Finset.sum_le_sum fun i _ ↦
            totalDegree_decodePolyMatrix_det_le hn (by omega) G_E i
      _ = n * ((n - 1) * (k - 1)) := by simp
      _ = n * (n - 1) * (k - 1) := by ring
  obtain ⟨m₀, hm₀_mem, hm₀_deg⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hP_ne) (fun s ↦ s.sum fun _ e ↦ e)
  let d : Fin n × Fin (k - 1) × Fin (n - 1) → ℕ := Finsupp.equivFunOnFinite m₀
  have hsum_eq : ∑ p, d p = P.totalDegree := by
    have h1 : P.totalDegree = m₀.sum fun _ e ↦ e := hm₀_deg
    have h2 : (m₀.sum fun _ e ↦ e) = ∑ p, d p :=
      Finsupp.sum_fintype m₀ (fun _ e ↦ e) (fun _ ↦ rfl)
    omega
  have hdeg_sum : P.totalDegree ≤ ∑ p, d p := hsum_eq.ge
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
    rw [Equiv.symm_apply_apply]
    exact MvPolynomial.mem_support_iff.mp hm₀_mem
  have hU : ∀ p, d p < (Finset.univ : Finset E).card := fun p ↦ by
    have hdp_le : d p ≤ ∑ q, d q :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    rw [Finset.card_univ]
    omega
  obtain ⟨B, _, hB_ne⟩ := MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero hdeg_sum hcoeff hU
  refine ⟨B, fun i hi ↦ hB_ne ?_⟩
  rw [MvPolynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [RingHom.map_det]
  exact hi

end PolynomialDecodingMatrix

/-! ### 4. MDS Code Achievability, Theorem 2, and Eq. (6) -/

section AchievabilityMain

private lemma pmfCondEntropyReal_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) :
    pmfCondEntropyReal (p.prod q) = pmfShannonEntropyReal p := by
  classical
  have hp_sum : ∑ x : X, (p x).toReal = 1 := by
    have h := congrArg ENNReal.toReal p.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, ENNReal.toReal_one] at h
  have hq_sum : ∑ y : Y, (q y).toReal = 1 := by
    have h := congrArg ENNReal.toReal q.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun y _ ↦ q.apply_ne_top y, ENNReal.toReal_one] at h
  have hsnd : (p.prod q).map Prod.snd = q := by
    ext y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hsum : ∀ x : X, ∑ y' : Y, (if y = y' then (p.prod q) (x, y') else 0) =
        (p.prod q) (x, y) := fun x ↦ by
      rw [Finset.sum_eq_single y
        (fun y' _ hy' ↦ by split_ifs with h <;> [exact absurd h.symm hy'; rfl])
        (fun h ↦ absurd (Finset.mem_univ y) h)]
      split_ifs <;> [rfl; contradiction]
    simp_rw [hsum, PMF.prod_apply, ← Finset.sum_mul]
    have hp_coe : ∑ x : X, p x = 1 :=
      (tsum_fintype (L := SummationFilter.unconditional X) (⇑p)).symm.trans p.tsum_coe
    rw [hp_coe, one_mul]
  have hjoint : pmfShannonEntropyReal (p.prod q) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      Fintype.sum_prod_type]
    simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, hq_sum, one_mul]
    · simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [pmfCondEntropyReal_def, hsnd, hjoint]; ring

private lemma pmf_pi_uniformFintype (ι X : Type*) [Fintype ι] [DecidableEq ι] [Fintype X]
    [Nonempty X] :
    PMF.pi (fun _ : ι ↦ PMF.uniformFintype X) = PMF.uniformFintype (ι → X) := by
  ext f
  rw [PMF.pi_apply, PMF.uniformFintype_apply]
  simp only [PMF.uniformFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    ← ENNReal.inv_pow, Nat.cast_pow]

private lemma pmf_uniformFintype_map_equiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformFintype X).map e = PMF.uniformFintype Y := by
  classical
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro x hx
    split_ifs with heq
    · exact absurd (e.symm_apply_apply x ▸ congrArg e.symm heq).symm hx
    · rfl

private lemma pmf_uniformFintype_prod (X Y : Type*) [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] :
    PMF.uniformFintype (X × Y) = (PMF.uniformFintype X).prod (PMF.uniformFintype Y) := by
  ext ⟨x, y⟩
  simp only [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

private lemma samplePMF_map_of_pure {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {L : ℕ} (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α L)
    (hu : ∀ i, proto.uCard i = 1) (u₀ : ∀ i : V, Fin (proto.uCard i)) {γ : Type*}
    (f : ((Fin L → ∀ i : V, α i) × (∀ i : V, Fin (proto.uCard i))) → γ) :
    (proto.samplePMF P).map f = (PMF.pi (fun _ : Fin L ↦ P)).map (fun z ↦ f (z, u₀)) := by
  classical
  have hu_eq : ∀ u : ∀ i : V, Fin (proto.uCard i), u = u₀ := fun u ↦ funext fun i ↦
    Fin.ext (by have := (u i).isLt; have := (u₀ i).isLt; have := hu i; omega)
  have hpi_u₀ : PMF.pi proto.randPMF u₀ = 1 := by
    have hsum := (PMF.pi proto.randPMF).tsum_coe
    rw [tsum_fintype, Finset.sum_eq_single u₀ (fun u _ hne ↦ absurd (hu_eq u) hne)
      (fun h ↦ absurd (Finset.mem_univ u₀) h)] at hsum
    exact hsum
  ext c
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single u₀ (fun u _ hne ↦ absurd (hu_eq u) hne)
    (fun h ↦ absurd (Finset.mem_univ u₀) h)]
  simp [SKAProtocol.samplePMF_apply, hpi_u₀]

private lemma isAchievableSKARate_mds_dim_one {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V} (hMDS : TauCeti.IsMDS C)
    (hk1 : Module.finrank F C = 1) :
    IsAchievableSKARate Finset.univ (linearCodeSourcePMF C) (Real.log (Fintype.card F)) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : V := Classical.arbitrary V
  have hinfo : ∀ i : V, TauCeti.IsInformationSet C {i} := fun i ↦
    (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS {i} (by simp [hk1])
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let proto : SKAProtocol V (fun _ ↦ F) 1 :=
    { uCard _ := 1
      randPMF _ := PMF.pure 0
      rounds := 0
      msgCard t := Fin.elim0 t
      speaker t := Fin.elim0 t
      msgFn t := Fin.elim0 t
      keyCard := Fintype.card F
      keyFn z _ := eF (z 0 i₀)
      dec i z_i _ _ := eF ((((hinfo i).equiv.symm (fun _ ↦ z_i 0)) : V → F) i₀) }
  have herr : ∀ i ∈ (Finset.univ : Finset V),
      proto.recoverErrorProb (linearCodeSourcePMF C) i = 0 := by
    intro i _
    rw [SKAProtocol.recoverErrorProb_eq_sum]
    refine Finset.sum_eq_zero fun ⟨z, u⟩ _ ↦ ?_
    by_cases hsamp : proto.samplePMF (linearCodeSourcePMF C) (z, u) = 0
    · rw [hsamp, ENNReal.toReal_zero, ite_self]
    · have hz0_mem : z 0 ∈ C := by
        rw [SKAProtocol.samplePMF_apply, mul_eq_zero, not_or] at hsamp
        have h0 : linearCodeSourcePMF C (z 0) ≠ 0 := fun h ↦
          hsamp.1 (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ 0) h)
        rw [← PMF.mem_support_iff, support_linearCodeSourcePMF] at h0
        exact h0
      have hc_eq : (hinfo i).equiv.symm (fun _ ↦ z 0 i) = ⟨z 0, hz0_mem⟩ :=
        (hinfo i).equiv.injective (by
          rw [LinearEquiv.apply_symm_apply]; ext ⟨j, hj⟩
          rw [TauCeti.IsInformationSet.equiv_apply]
          rcases Set.mem_singleton_iff.mp hj with rfl; rfl)
      have hkd : proto.keyFn z u = proto.dec i (fun k ↦ z k i) (u i) (proto.transcript z u) := by
        change eF (z 0 i₀) = eF ((((hinfo i).equiv.symm (fun _ ↦ z 0 i)) : V → F) i₀)
        rw [hc_eq]
      simp [hkd]
  have hsec : proto.secrecyGap (linearCodeSourcePMF C) = 0 := by
    let _ : Fintype C := Fintype.ofFinite C
    let eC0 : ↥C ≃ F :=
      { toFun c := (c : V → F) i₀
        invFun a := (hinfo i₀).equiv.symm (fun _ ↦ a)
        left_inv c := (hinfo i₀).equiv.injective (by
          rw [LinearEquiv.apply_symm_apply]; ext ⟨j, hj⟩
          rw [TauCeti.IsInformationSet.equiv_apply]
          rcases Set.mem_singleton_iff.mp hj with rfl; rfl)
        right_inv a := by
          simpa using (hinfo i₀).equiv_symm_apply (fun _ ↦ a) ⟨i₀, Set.mem_singleton i₀⟩ }
    let eKey : ↥C ≃ Fin proto.keyCard := eC0.trans eF
    let eFin1 : (Fin 1 → ↥C) ≃ ↥C := Equiv.funUnique (Fin 1) ↥C
    have _ : Nonempty (Fin proto.keyCard) := ⟨eKey 0⟩
    let tr0 : ∀ t : Fin proto.rounds, Fin (proto.msgCard t) := fun t ↦ Fin.elim0 t
    have htr_eq : ∀ t : (∀ t : Fin proto.rounds, Fin (proto.msgCard t)), t = tr0 :=
      fun _ ↦ funext fun s ↦ Fin.elim0 s
    have hkt_eq : proto.keyTranscriptPMF (linearCodeSourcePMF C) =
        (PMF.uniformFintype (Fin proto.keyCard)).prod (PMF.pure tr0) := by
      rw [SKAProtocol.keyTranscriptPMF_def, samplePMF_map_of_pure _ _ (fun _ ↦ rfl) (fun _ ↦ 0)]
      have hpi_eq : (PMF.pi fun _ : Fin 1 ↦ linearCodeSourcePMF C) =
          (PMF.uniformFintype (Fin 1 → ↥C)).map (fun c k ↦ (c k : V → F)) := by
        rw [linearCodeSourcePMF_eq C,
          ← pmf_pi_map (fun _ ↦ PMF.uniformFintype C) (fun _ ↦ Subtype.val),
          pmf_pi_uniformFintype]
      rw [hpi_eq, PMF.map_comp]
      dsimp only
      have hcomp : ((fun z : Fin 1 → V → F ↦ (proto.keyFn z (fun _ ↦ 0),
            proto.transcript z (fun _ ↦ 0))) ∘ fun (c : Fin 1 → ↥C) k ↦ (c k : V → F)) =
          (fun k ↦ (k, tr0)) ∘ ⇑(eFin1.trans eKey) :=
        funext fun _ ↦ Prod.ext rfl (htr_eq _)
      rw [hcomp, ← PMF.map_comp, pmf_uniformFintype_map_equiv (eFin1.trans eKey)]
      ext ⟨k, tr⟩
      rw [htr_eq tr, PMF.map_apply, PMF.prod_apply, PMF.pure_apply]
      split_ifs with h
      · rw [mul_one, tsum_fintype, Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [hk'.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
      · exact absurd rfl h
    rw [SKAProtocol.secrecyGap_def, hkt_eq, pmfCondEntropyReal_prod,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin, sub_self]
  simpa using isAchievableSKARate_of_oneShot (by norm_num) proto hsec herr

private lemma isAchievableSKARate_mds_mid {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V} (hMDS : TauCeti.IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkn : Module.finrank F C ≤ Fintype.card V - 1) :
    IsAchievableSKARate Finset.univ (linearCodeSourcePMF C)
      ((((Fintype.card V - Module.finrank F C : ℕ) : ℝ) /
        ((Fintype.card V - 1 : ℕ) : ℝ)) * Real.log (Fintype.card F)) := by
  classical
  let n : ℕ := Fintype.card V
  let k : ℕ := Module.finrank F C
  have hn : 1 ≤ n := by omega
  have hm_pos : 1 ≤ n - 1 := by omega
  let eV : V ≃ Fin n := Fintype.equivFin V
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  let N : ℕ := n * (n - 1) * (k - 1)
  let E := LargeFieldExt F N
  let _ : Fintype E := Fintype.ofFinite E
  have _ : DecidableEq E := Classical.decEq E
  have hcardE : N < Fintype.card E := largeFieldExt_card_gt F N
  let d : ℕ := Module.finrank F E
  have hd : 1 ≤ d := one_le_finrank_largeFieldExt F N
  let G_E : Matrix (Fin k) (Fin n) E := Matrix.of fun c j ↦ algebraMap F E (G c (eV.symm j))
  have hG_E : ∀ (idx : Fin k → Fin n), Function.Injective idx →
      (Matrix.of (fun r c : Fin k ↦ G_E c (idx r))).det ≠ 0 :=
    fun idx hidx ↦ mds_col_det_ne_zero hMDS hG hli rfl (eV.symm ∘ idx) (eV.symm.injective.comp hidx)
  obtain ⟨B, hB⟩ := exists_simultaneous_decoding_coeffs hk2 hkn hcardE G_E hG_E
  let L_block : ℕ := (n - 1) * d
  have hL_pos : 1 ≤ L_block := Nat.mul_pos hm_pos hd
  let bE : Module.Basis (Fin d) F E := Module.finBasis F E
  let eC : ↥C ≃ₗ[F] (Fin k → F) := (hG.encodingEquiv hli).symm
  let W := Fin (n - 1) → Fin k → E
  let e2 : (Fin (n - 1) × Fin d → Fin k → F) ≃ₗ[F] (Fin (n - 1) → Fin k → Fin d → F) :=
    { toFun f ℓ c' t := f (ℓ, t) c', map_add' _ _ := rfl, map_smul' _ _ := rfl,
      invFun g p c' := g p.1 c' p.2, left_inv _ := rfl, right_inv _ := rfl }
  let eW : (Fin L_block → ↥C) ≃ₗ[F] W :=
    (((LinearEquiv.funCongrLeft F ↥C finProdFinEquiv).trans
        (LinearEquiv.piCongrRight fun _ ↦ eC)).trans e2).trans
      (LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun _ ↦ bE.equivFun.symm)
  let obs (z_i : Fin L_block → F) (ℓ : Fin (n - 1)) : E :=
    bE.equivFun.symm (fun t : Fin d ↦ z_i (finProdFinEquiv (ℓ, t)))
  have hobs_eq : ∀ (c : Fin L_block → ↥C) (i : V) (ℓ : Fin (n - 1)),
      obs (fun m ↦ (c m : V → F) i) ℓ = ∑ c' : Fin k, G_E c' (eV i) * eW c ℓ c' := by
    intro c i ℓ
    dsimp only [obs]
    rw [bE.equivFun_symm_apply]
    have hcoord : ∀ t : Fin d, (c (finProdFinEquiv (ℓ, t)) : V → F) i =
        ∑ c' : Fin k, eC (c (finProdFinEquiv (ℓ, t))) c' * G c' i := by
      intro t
      have hcw : c (finProdFinEquiv (ℓ, t)) =
          (hG.encodingEquiv hli) (eC (c (finProdFinEquiv (ℓ, t)))) :=
        (eC.symm_apply_apply _).symm
      conv_lhs => rw [hcw, hG.coe_encodingEquiv_apply hli]
      simp [Matrix.vecMul_apply, dotProduct]; rfl
    simp_rw [hcoord, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hsm : ∀ t : Fin d, (eC (c (finProdFinEquiv (ℓ, t))) c' * G c' i) • bE t =
        G c' i • (eC (c (finProdFinEquiv (ℓ, t))) c' • bE t) := fun t ↦ by
      rw [mul_comm, mul_smul]
    simp_rw [hsm, ← Finset.smul_sum, ← bE.equivFun_symm_apply, Algebra.smul_def]
    congr 1
    change algebraMap F E (G c' i) = algebraMap F E (G c' (eV.symm (eV i)))
    rw [eV.symm_apply_apply]
  let F_map : W →ₗ[F] (Fin n → Fin (k - 1) → E) :=
    { toFun w j r := ∑ ℓ : Fin (n - 1), B (j, r, ℓ) * ∑ c' : Fin k, G_E c' j * w ℓ c'
      map_add' u v := funext fun j ↦ funext fun r ↦ by
        dsimp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [← mul_add, ← Finset.sum_add_distrib]
          exact congrArg (B (j, r, ℓ) * ·)
            (Finset.sum_congr rfl fun c' _ ↦ mul_add (G_E c' j) (u ℓ c') (v ℓ c'))
      map_smul' a w := funext fun j ↦ funext fun r ↦ by
        dsimp only [RingHom.id_apply, Pi.smul_apply]
        conv_rhs => rw [Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_left_comm (algebraMap F E a) (B (j, r, ℓ))]
        refine congrArg (B (j, r, ℓ) * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [show (a • w) ℓ c' = a • w ℓ c' from rfl, Algebra.smul_def]
        ring }
  let K_dim : ℕ := (n - k) * d
  have hdim : K_dim ≤ Module.finrank F (LinearMap.ker F_map) := by
    have hW_dim : Module.finrank F W = (n - 1) * (k * d) := by
      simp [W, Module.finrank_pi_fintype, d]
    have hY_dim : Module.finrank F (Fin n → Fin (k - 1) → E) = n * ((k - 1) * d) := by
      simp [Module.finrank_pi_fintype, d]
    have hrg_le : Module.finrank F (LinearMap.range F_map) ≤ n * ((k - 1) * d) :=
      hY_dim ▸ Submodule.finrank_le _
    have hrk := LinearMap.finrank_range_add_finrank_ker F_map
    have hnat : (n - k) + n * (k - 1) = (n - 1) * k := by
      zify [show k ≤ n from by omega, show 1 ≤ k from by omega, hn]; ring
    have hmul : K_dim + n * ((k - 1) * d) = (n - 1) * (k * d) := by
      calc K_dim + n * ((k - 1) * d) = ((n - k) + n * (k - 1)) * d := by ring
        _ = ((n - 1) * k) * d := by rw [hnat]
        _ = (n - 1) * (k * d) := by ring
    omega
  let bKer := Module.finBasis F (LinearMap.ker F_map)
  let vKer : Fin K_dim → W := fun idx ↦ (bKer (Fin.castLE hdim idx)).1
  let K₀ : Submodule F W := Submodule.span F (Set.range vKer)
  have hK₀_le : K₀ ≤ LinearMap.ker F_map :=
    Submodule.span_le.mpr (by rintro _ ⟨idx, rfl⟩; exact (bKer _).2)
  have hvKer_li : LinearIndependent F vKer :=
    (bKer.linearIndependent.comp _ (Fin.castLE_injective hdim)).map'
      (LinearMap.ker F_map).subtype (Submodule.ker_subtype _)
  have hfinK₀ : Module.finrank F K₀ = K_dim := by simpa [K₀] using finrank_span_eq_card hvKer_li
  obtain ⟨R'', hcompl⟩ := Submodule.exists_isCompl K₀
  let eSplit : W ≃ₗ[F] (K₀ × R'') := (K₀.prodEquivOfIsCompl R'' hcompl).symm
  have hF_split : ∀ w : W, F_map w = F_map ((eSplit w).2 : W) := fun w ↦ by
    have hw : w = ((eSplit w).1 : W) + ((eSplit w).2 : W) := by
      have h1 := congrArg id (eSplit.symm_apply_apply w).symm
      simpa [eSplit, Submodule.coe_prodEquivOfIsCompl, LinearMap.coprod_apply] using h1
    conv_lhs => rw [hw]
    rw [map_add, LinearMap.mem_ker.mp (hK₀_le (eSplit w).1.2), zero_add]
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Fintype R'' := Fintype.ofFinite R''
  let eK₀ : K₀ ≃ Fin (Fintype.card K₀) := Fintype.equivFin K₀
  let eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let proto : SKAProtocol V (fun _ ↦ F) L_block :=
    { uCard _ := 1
      randPMF _ := PMF.pure 0
      rounds := n * (k - 1)
      msgCard _ := Fintype.card E
      speaker t := eV.symm (finProdFinEquiv.symm t).1
      msgFn t z_i _ _ :=
        let jr := finProdFinEquiv.symm t
        eE (∑ ℓ : Fin (n - 1), B (jr.1, jr.2, ℓ) * obs z_i ℓ)
      keyCard := Fintype.card K₀
      keyFn z _ :=
        if hz : ∀ m, z m ∈ C then eK₀ (eSplit (eW fun m ↦ ⟨z m, hz m⟩)).1 else 0
      dec i z_i _ tr :=
        let i_fin : Fin n := eV i
        let M_i := (MvPolynomial.eval B).mapMatrix (decodePolyMatrix hn G_E i_fin)
        let rhs_i : Fin k × Fin (n - 1) → E := fun ⟨a, ℓ⟩ ↦
          if ha : a.val = 0 then obs z_i ℓ
          else
            let r : Fin (k - 1) := ⟨a.val - 1, by omega⟩
            let j : Fin n := (otherEquiv hn i_fin (cycSub n k ℓ r)).1
            eE.symm (tr (finProdFinEquiv (j, r)))
        let w_vec := M_i⁻¹ *ᵥ rhs_i
        eK₀ (eSplit (fun ℓ c' ↦ w_vec (c', ℓ))).1 }
  have htr_val : ∀ (c : Fin L_block → ↥C) (u : ∀ i : V, Fin (proto.uCard i))
      (j : Fin n) (r : Fin (k - 1)),
      eE.symm (proto.transcript (fun m ↦ (c m : V → F)) u (finProdFinEquiv (j, r))) =
        F_map (eW c) j r := by
    intro c u j r
    rw [SKAProtocol.transcript_apply]
    dsimp only [proto]
    rw [finProdFinEquiv.symm_apply_apply (j, r), eE.symm_apply_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hobs_eq c (eV.symm j) ℓ, eV.apply_symm_apply]
  have herr : ∀ i ∈ (Finset.univ : Finset V),
      proto.recoverErrorProb (linearCodeSourcePMF C) i = 0 := by
    intro i _
    rw [SKAProtocol.recoverErrorProb_eq_sum]
    refine Finset.sum_eq_zero fun ⟨z, u⟩ _ ↦ ?_
    by_cases hsamp : proto.samplePMF (linearCodeSourcePMF C) (z, u) = 0
    · rw [hsamp, ENNReal.toReal_zero, ite_self]
    · have hz_mem : ∀ m : Fin L_block, z m ∈ C := fun m ↦ by
        rw [SKAProtocol.samplePMF_apply, mul_eq_zero, not_or] at hsamp
        have hm : linearCodeSourcePMF C (z m) ≠ 0 := fun h ↦
          hsamp.1 (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ m) h)
        rw [← PMF.mem_support_iff, support_linearCodeSourcePMF] at hm
        exact hm
      let c : Fin L_block → ↥C := fun m ↦ ⟨z m, hz_mem m⟩
      let w : W := eW c
      let i_fin : Fin n := eV i
      let M_i := (MvPolynomial.eval B).mapMatrix (decodePolyMatrix hn G_E i_fin)
      let rhs_i : Fin k × Fin (n - 1) → E := fun ⟨a, ℓ⟩ ↦
        if ha : a.val = 0 then obs (fun m ↦ z m i) ℓ
        else
          let r : Fin (k - 1) := ⟨a.val - 1, by omega⟩
          let j : Fin n := (otherEquiv hn i_fin (cycSub n k ℓ r)).1
          eE.symm (proto.transcript z u (finProdFinEquiv (j, r)))
      let w_vec : Fin k × Fin (n - 1) → E := fun p ↦ w p.2 p.1
      have hmul_eq : M_i *ᵥ w_vec = rhs_i := by
        ext ⟨a, ℓ⟩
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_prod_type]
        simp only [M_i, RingHom.mapMatrix_apply, Matrix.map_apply, decodePolyMatrix,
          Matrix.of_apply, rhs_i]
        by_cases ha : a.val = 0
        · simp only [ha, ↓reduceDIte]
          have hinner : ∀ c' : Fin k,
              (∑ ℓ' : Fin (n - 1), (MvPolynomial.eval B)
                (if ℓ = ℓ' then MvPolynomial.C (G_E c' i_fin) else 0) * w_vec (c', ℓ')) =
                G_E c' i_fin * w ℓ c' := fun c' ↦ by
            rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ by simp [hne.symm])
              (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
            simp [w_vec]
          trans ∑ c' : Fin k, G_E c' i_fin * w ℓ c'
          · exact Finset.sum_congr rfl fun c' _ ↦ hinner c'
          · exact (hobs_eq c i ℓ).symm
        · simp only [ha, ↓reduceDIte]
          let r : Fin (k - 1) := ⟨a.val - 1, by omega⟩
          let j : Fin n := (otherEquiv hn i_fin (cycSub n k ℓ r)).1
          have hz_c : z = fun m ↦ (c m : V → F) := rfl
          rw [hz_c, htr_val c u j r]
          dsimp only [F_map, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, w_vec]
          ring
      have hinv : M_i⁻¹ *ᵥ rhs_i = w_vec := by
        rw [← hmul_eq, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB i_fin)), Matrix.one_mulVec]
      have hw_rec : (fun ℓ c' ↦ (M_i⁻¹ *ᵥ rhs_i) (c', ℓ)) = w := by rw [hinv]
      have hkd : proto.keyFn z u = proto.dec i (fun m ↦ z m i) (u i) (proto.transcript z u) := by
        change (if hz : ∀ m, z m ∈ C then eK₀ (eSplit (eW fun m ↦ ⟨z m, hz m⟩)).1 else 0) =
          eK₀ (eSplit (fun ℓ c' ↦ (M_i⁻¹ *ᵥ rhs_i) (c', ℓ))).1
        split_ifs; rw [hw_rec]
      simp [hkd]
  have hsec : proto.secrecyGap (linearCodeSourcePMF C) = 0 := by
    have _ : Nonempty (Fin proto.keyCard) := ⟨eK₀ 0⟩
    let eTr : (Fin n → Fin (k - 1) → E) ≃
        (∀ t : Fin proto.rounds, Fin (proto.msgCard t)) :=
      { toFun f t := eE (f (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
        invFun tr j r := eE.symm (tr (finProdFinEquiv (j, r)))
        left_inv _ := funext fun _ ↦ funext fun _ ↦ by simp
        right_inv tr := funext fun t ↦ by
          dsimp only
          rw [eE.apply_symm_apply]
          exact Fin.ext (congrArg (fun s : Fin proto.rounds ↦ (tr s).val)
            (finProdFinEquiv.apply_symm_apply t)) }
    have hkt_eq : proto.keyTranscriptPMF (linearCodeSourcePMF C) =
        (PMF.uniformFintype (Fin proto.keyCard)).prod
          ((PMF.uniformFintype R'').map (eTr ∘ fun r₀ : R'' ↦ F_map r₀.1)) := by
      rw [SKAProtocol.keyTranscriptPMF_def, samplePMF_map_of_pure _ _ (fun _ ↦ rfl) (fun _ ↦ 0)]
      let _ : Fintype C := Fintype.ofFinite C
      have hpi_eq : (PMF.pi fun _ : Fin L_block ↦ linearCodeSourcePMF C) =
          (PMF.uniformFintype (Fin L_block → ↥C)).map (fun c m ↦ (c m : V → F)) := by
        rw [linearCodeSourcePMF_eq C,
          ← pmf_pi_map (fun _ ↦ PMF.uniformFintype C) (fun _ ↦ Subtype.val),
          pmf_pi_uniformFintype]
      rw [hpi_eq, PMF.map_comp]
      dsimp only
      let g : K₀ × R'' → Fin proto.keyCard × (∀ t : Fin proto.rounds, Fin (proto.msgCard t)) :=
        Prod.map eK₀ (eTr ∘ fun r₀ : R'' ↦ F_map r₀.1)
      have hcomp : ((fun z : Fin L_block → V → F ↦
            (proto.keyFn z (fun _ ↦ 0), proto.transcript z (fun _ ↦ 0))) ∘
            fun (c : Fin L_block → ↥C) m ↦ (c m : V → F)) =
          g ∘ (eSplit.toEquiv ∘ eW.toEquiv) := by
        refine funext fun c ↦ Prod.ext ?_ (funext fun t ↦ Fin.ext ?_)
        · have hz : ∀ m, (c m : V → F) ∈ C := fun m ↦ (c m).2
          change (if hz' : ∀ m, (c m : V → F) ∈ C then
            eK₀ (eSplit (eW fun m ↦ ⟨(c m : V → F), hz' m⟩)).1 else 0) = _
          split_ifs; rfl
        · dsimp only [Function.comp_def, Prod.map, g, eTr]
          let jr := finProdFinEquiv.symm t
          have ht : t = finProdFinEquiv jr := (finProdFinEquiv.apply_symm_apply t).symm
          have h1 := htr_val c (fun _ ↦ 0) jr.1 jr.2
          rw [← ht] at h1
          have h2 : proto.transcript (fun m ↦ (c m : V → F)) (fun _ ↦ 0) t =
              eE (F_map (eW c) jr.1 jr.2) := by
            simpa using congrArg eE h1
          rw [h2, hF_split (eW c)]; rfl
      rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, pmf_uniformFintype_map_equiv eW.toEquiv,
        pmf_uniformFintype_map_equiv eSplit.toEquiv, pmf_uniformFintype_prod]
      dsimp only [g]
      rw [pmf_prod_map, pmf_uniformFintype_map_equiv eK₀]
    rw [SKAProtocol.secrecyGap_def, hkt_eq, pmfCondEntropyReal_prod,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin, sub_self]
  have hach := isAchievableSKARate_of_oneShot hL_pos proto hsec herr
  have hrate : Real.log (proto.keyCard : ℝ) / (L_block : ℝ) =
      (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * Real.log (Fintype.card F) := by
    have hcard_K₀ : proto.keyCard = Fintype.card F ^ K_dim := by
      change Fintype.card K₀ = Fintype.card F ^ K_dim
      rw [Module.card_eq_pow_finrank (K := F) (V := K₀), hfinK₀]
    rw [hcard_K₀, Nat.cast_pow, Real.log_pow]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hL_cast : (L_block : ℝ) = ((n - 1 : ℕ) : ℝ) * (d : ℝ) := by push_cast [L_block]; rfl
    have hK_cast : (K_dim : ℝ) = ((n - k : ℕ) : ℝ) * (d : ℝ) := by push_cast [K_dim]; rfl
    rw [hK_cast, hL_cast]; field_simp [hd_pos.ne']
  rwa [hrate] at hach

/-- **MDS Achievability (`main.tex:285–359`)**: for any `(n, k)` MDS linear code `C` over a finite
field `F` with `2 ≤ Fintype.card V` terminals all active, the rate $\frac{n - k}{n - 1} \log |F|$
is achievable. -/
theorem isAchievableSKARate_linearCodeSourcePMF_of_isMDS {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    IsAchievableSKARate Finset.univ (linearCodeSourcePMF C)
      ((((Fintype.card V - Module.finrank F C : ℕ) : ℝ) /
        ((Fintype.card V - 1 : ℕ) : ℝ)) * Real.log (Fintype.card F)) := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hk_le : Module.finrank F C ≤ Fintype.card V := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have h1 : Module.finrank F C = 1 := hk1.symm
    have hdiv : (((Fintype.card V - Module.finrank F C : ℕ) : ℝ) /
          ((Fintype.card V - 1 : ℕ) : ℝ)) * Real.log (Fintype.card F) =
        Real.log (Fintype.card F) := by
      rw [h1, div_self (by exact_mod_cast (Nat.sub_pos_of_lt hV).ne'), one_mul]
    rw [hdiv]
    exact isAchievableSKARate_mds_dim_one hV hMDS h1
  · rcases eq_or_lt_of_le hk_le with hkn | hkn_lt
    · rw [hkn, Nat.sub_self, Nat.cast_zero, zero_div, zero_mul]
      exact isAchievableSKARate_zero Finset.univ (linearCodeSourcePMF C)
    · exact isAchievableSKARate_mds_mid hV hMDS hk2 (by omega)

/-- **Theorem 2 (`main.tex:285–287`)**: for an `(n, k)` MDS linear code `C` over a finite field `F`
with `2 ≤ Fintype.card V` and all terminals active (`A = Finset.univ`),
$C_{\mathrm{S}}(\mathrm{univ}, Z_V) = \frac{n - k}{n - 1} \log |F|$. -/
theorem theorem2_mds_secretKeyCapacity_eq {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    secretKeyCapacity Finset.univ (linearCodeSourcePMF C) =
      (((Fintype.card V - Module.finrank F C : ℕ) : ℝ) /
        ((Fintype.card V - 1 : ℕ) : ℝ)) * Real.log (Fintype.card F) := by
  refine le_antisymm (secretKeyCapacity_le_of_isMDS hV hMDS) ?_
  rw [secretKeyCapacity_def]
  refine le_csSup ?_ (isAchievableSKARate_linearCodeSourcePMF_of_isMDS hV hMDS)
  let _ : DecidableEq V := Classical.decEq V
  exact ⟨partitionDivBound (linearCodeSourcePMF C) ⊥, fun R hR ↦
    isAchievableSKARate_le_partitionDivBound hR ⊥ (by simpa [Finpartition.card_bot] using hV)
      fun P₀ hP₀ ↦ by simpa [Finset.inter_univ] using Finpartition.nonempty_of_mem_parts _ hP₀⟩

/-- **Eq. (6) MDS Chan et al. MMI duality (`main.tex:328–330`)**: in the no-helper setting
(`A = Finset.univ`) for any `(n, k)` MDS linear code `C` with `2 ≤ Fintype.card V`,
$C_{\mathrm{S}}(\mathrm{univ}, Z_V) = I(Z_V)$. -/
theorem eq6_mds_secretKeyCapacity_eq_chanMMI {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    secretKeyCapacity Finset.univ (linearCodeSourcePMF C) = chanMMI (linearCodeSourcePMF C) :=
  (theorem2_mds_secretKeyCapacity_eq hV hMDS).trans
    (chanMMI_linearCodeSourcePMF_of_isMDS hV hMDS).symm

local instance instFactPrimeFiveAchievability : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness for Theorem 2 and Eq. (6) in the `2 ≤ k ≤ n - 1` regime: the `(4, 2)`
Reed–Solomon code over `ZMod 5` achieves `secretKeyCapacity = (2 / 3) * Real.log 5 = chanMMI`. -/
theorem exists_zmod_five_rs_secretKeyCapacity_eq :
    ∃ (S : RSEncoding (ZMod 5) 4 2),
      secretKeyCapacity Finset.univ (linearCodeSourcePMF S.code) = (2 / 3 : ℝ) * Real.log 5 ∧
        secretKeyCapacity Finset.univ (linearCodeSourcePMF S.code) =
          chanMMI (linearCodeSourcePMF S.code) := by
  obtain ⟨S⟩ := RSEncoding.exists_rsEncoding_zmod_five
  have hMDS := S.isMDS
  have hfin : Module.finrank (ZMod 5) S.code = 2 := by
    rw [RSEncoding.code_def]
    exact TauCeti.finrank_grsCode S.evalPts_injective S.v (by simp)
  have hcap := theorem2_mds_secretKeyCapacity_eq (by simp : 2 ≤ Fintype.card (Fin 4)) hMDS
  rw [Fintype.card_fin, hfin, ZMod.card] at hcap
  norm_num at hcap
  exact ⟨S, hcap, eq6_mds_secretKeyCapacity_eq_chanMMI (by simp) hMDS⟩

end AchievabilityMain

end Papers.arxiv_2512_18025

end
