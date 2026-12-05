module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Reductions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Signature `EncodedTemplate` Bridge and Number-Theoretic Helpers

This module provides shared infrastructure used across Sections 4 and 6 of Larrauri
(`arXiv:2504.04639`):

- `RelaxTemplateSet`: the arbitrary-signature family `S^Q_k` of valid finite templates `(A, B)`
  with `|A| ≤ k` solved by relaxation algorithm `Q ∈ {AIP, BLP, BLP+AIP}` (`main.tex:466`).
- `completeTemplateToEncoded`, `primrec_completeTemplateToEncoded`,
  `completeTemplateToEncoded_valid_iff`, and `polMinion_completeTemplateToEncoded_iso`:
  primitive-recursive embedding of fixed complete-signature templates `(K_r^h, B)` into
  `EncodedTemplate` preserving validity and polymorphism minions up to isomorphism.
- `undecidable_encodedTemplate_of_complete` and `undecidable_relaxTemplateSet_of_complete`:
  lifting undecidability from `(K_r^h, B)` to `EncodedTemplate` and `RelaxTemplateSet Q r`.
- `pow2_mul_pow3_inj`: uniqueness of exponents in `2^m * 3^n` (used by `AIPGrid` and `BLP`).
-/

public section

namespace Papers.arxiv_2504_04639

/-! ### `EncodedTemplate` Lifting for Complete Templates `(K_r^h, B)` -/

/-- The family `S^Q_k` of valid finite templates `(A, B)` with `|A| ≤ k` solved by relaxation
algorithm `Q ∈ {AIP, BLP, BLP+AIP}` (`main.tex:466`). -/
@[expose] def RelaxTemplateSet (Q : RelaxAlg) (k : ℕ) (T : EncodedTemplate) : Prop :=
  T.sizeA ≤ k ∧ ∃ h : T.IsValid, AlgSolves Q ⟨T.leftStruct, T.rightStruct, h⟩

/-- Characterization of `RelaxTemplateSet` via minion homomorphisms. -/
theorem relaxTemplateSet_iff (Q : RelaxAlg) (k : ℕ) (T : EncodedTemplate) :
    RelaxTemplateSet Q k T ↔
      T.sizeA ≤ k ∧ T.IsValid ∧
        HasMinionHom (relaxMinion Q)
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct) := by
  unfold RelaxTemplateSet
  constructor
  · rintro ⟨hsz, hval, hsol⟩
    exact ⟨hsz, hval, (algSolves_iff_hasMinionHom Q ⟨T.leftStruct, T.rightStruct, hval⟩).mp hsol⟩
  · rintro ⟨hsz, hval, hhom⟩
    exact ⟨hsz, hval, (algSolves_iff_hasMinionHom Q ⟨T.leftStruct, T.rightStruct, hval⟩).mpr hhom⟩

/-- Embed a finite complete-signature template `(K_r^h, B)` into `EncodedTemplate`. -/
@[expose] noncomputable def completeTemplateToEncoded (r h : ℕ+)
    (B : FinRelStruct (completeSig r h)) : EncodedTemplate where
  arities := [(completeSig r h).ar (completeSym r h)]
  sizeA := r.val
  sizeB := B.size
  relsA
    | ⟨0, _⟩ => (completeStruct r h).rels (completeSym r h)
  relsB
    | ⟨0, _⟩ => B.rels (completeSym r h)

/-- `completeTemplateToEncoded r h B` has left domain size `r`. -/
@[simp] theorem completeTemplateToEncoded_sizeA (r h : ℕ+) (B : FinRelStruct (completeSig r h)) :
    (completeTemplateToEncoded r h B).sizeA = r.val := rfl

/-- Converting `B : FinRelStruct (completeSig r h)` to `EncodedTemplate` is primitive recursive. -/
theorem primrec_completeTemplateToEncoded (r h : ℕ+) :
    Primrec (completeTemplateToEncoded r h) := by
  apply primrec_encodedTemplate_of_raw
  let ar0 := ((completeSig r h).ar (completeSym r h)).val
  let tblA : List (List ℕ) :=
    ((completeStruct r h).rels (completeSym r h)).map fun t =>
      (List.finRange ((completeSig r h).ar (completeSym r h))).map fun j => (t j).val
  have hraw : Primrec (finRelStructToRaw (sig := completeSig r h)) :=
    primrec_finRelStructToRaw (completeSig r h)
  have hsz : Primrec (fun B : FinRelStruct (completeSig r h) => B.size) :=
    (Primrec.fst.comp hraw).of_eq fun B => finRelStructToRaw_fst B
  have htblB : Primrec (fun B : FinRelStruct (completeSig r h) =>
      (finRelStructToRaw B).2.getD 0 []) :=
    (Primrec.list_getD []).comp (Primrec.snd.comp hraw) (Primrec.const 0)
  have hbuild : Primrec (fun B : FinRelStruct (completeSig r h) =>
      (([ar0], (r.val, B.size)), ([tblA], [(finRelStructToRaw B).2.getD 0 []]))) :=
    Primrec.pair
      (Primrec.pair (Primrec.const [ar0]) (Primrec.pair (Primrec.const r.val) hsz))
      (Primrec.pair (Primrec.const [tblA]) (Primrec.list_cons.comp htblB (Primrec.const [])))
  refine hbuild.of_eq fun B => ?_
  refine Prod.ext (by rw [encodedTemplateToRaw_fst]; rfl)
    (Prod.ext (by rw [encodedTemplateToRaw_snd_fst]; rfl) ?_)
  rw [encodedTemplateToRaw_snd_snd]
  unfold completeTemplateToEncoded
  have hsym0 : (FinEnum.equiv (α := (completeSig r h).Sym)).symm
      ((List.finRange (FinEnum.card (completeSig r h).Sym))[0]'(by
        have : FinEnum.card (completeSig r h).Sym = 1 := rfl
        simp [this])) = completeSym r h := rfl
  have hget : (finRelStructToRaw B).2.getD 0 [] =
      (B.rels (completeSym r h)).map fun t =>
        (List.finRange ((completeSig r h).ar (completeSym r h))).map fun j => (t j).val := by
    rw [finRelStructToRaw_snd]
    have hcard : FinEnum.card (completeSig r h).Sym = 1 := rfl
    rw [List.getD_eq_getElem _ _ (by simp [hcard]), List.getElem_map]
    exact congrArg (fun R => (B.rels R).map fun t =>
      (List.finRange ((completeSig r h).ar R)).map fun j => (t j).val) hsym0
  rw [hget]
  rfl

/-- Validity of `completeTemplateToEncoded r h B` coincides with `K_r^h → B`. -/
theorem completeTemplateToEncoded_valid_iff (r h : ℕ+) (B : FinRelStruct (completeSig r h)) :
    (completeTemplateToEncoded r h B).IsValid ↔
      HasHom (completeStruct r h).toRelStruct B.toRelStruct := by
  rw [EncodedTemplate.isValid_iff]
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨H.toFun, fun R t ht => ?_⟩⟩
    cases R
    exact H.map_rel ⟨0, by simp [completeTemplateToEncoded]⟩ t ht
  · rintro ⟨H⟩
    refine ⟨⟨H.toFun, fun i t ht => ?_⟩⟩
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := by simp [completeTemplateToEncoded] at hi; omega
    subst hi0
    exact H.map_rel (completeSym r h) t ht

/-- Polymorphism minions of `(K_r^h, B)` and `completeTemplateToEncoded r h B` are isomorphic. -/
def polMinion_completeTemplateToEncoded_iso (r h : ℕ+) (B : FinRelStruct (completeSig r h)) :
    MinionIso
      (polMinion (completeStruct r h).toRelStruct B.toRelStruct)
      (polMinion (completeTemplateToEncoded r h B).leftStruct.toRelStruct
        (completeTemplateToEncoded r h B).rightStruct.toRelStruct) where
  toEquiv :=
    { toFun := fun f =>
        { toFun := f.toFun
          map_rel := fun i t ht => by
            rcases i with ⟨i, hi⟩
            have hi0 : i = 0 := by simp [completeTemplateToEncoded] at hi; omega
            subst hi0
            exact f.map_rel (completeSym r h) t ht }
      invFun := fun g =>
        { toFun := g.toFun
          map_rel := fun R t ht => by
            cases R
            exact g.map_rel ⟨0, by simp [completeTemplateToEncoded]⟩ t ht }
      left_inv := fun _ => by apply RelHom.ext; funext _; rfl
      right_inv := fun _ => by apply RelHom.ext; funext _; rfl }
  map_minor _ _ := by apply RelHom.ext; funext _; rfl

/-- Lift undecidability of `M → Pol(K_r^h, B)` (with `M(1)` nonempty) to the arbitrary-signature
`EncodedTemplate` family `{T | T.sizeA ≤ r ∧ T.IsValid ∧ M → Pol(T)}`. -/
theorem undecidable_encodedTemplate_of_complete {M : Minion} {r h : ℕ+}
    (hM1 : Nonempty (M.Elem 1))
    (hUndec : ¬ ComputablePred (fun B : FinRelStruct (completeSig r h) =>
      HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct))) :
    ¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ r.val ∧ T.IsValid ∧
        HasMinionHom M (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct)) := by
  intro hDec
  apply hUndec
  refine ComputablePred.computable_of_manyOneReducible
    ⟨completeTemplateToEncoded r h, (primrec_completeTemplateToEncoded r h).to_comp, fun B => ?_⟩
    hDec
  have hIso := polMinion_completeTemplateToEncoded_iso r h B
  have hHomIff : HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct) ↔
      HasMinionHom M (polMinion (completeTemplateToEncoded r h B).leftStruct.toRelStruct
        (completeTemplateToEncoded r h B).rightStruct.toRelStruct) :=
    ⟨fun ⟨H⟩ => ⟨hIso.toHom.comp H⟩, fun ⟨H⟩ => ⟨hIso.symm.toHom.comp H⟩⟩
  rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff, ← hHomIff]
  constructor
  · intro hMP
    refine ⟨le_rfl, ?_, hMP⟩
    obtain ⟨f⟩ := hM1
    obtain ⟨H⟩ := hMP
    let p := H.toFun f
    exact ⟨⟨fun a => p.toFun (fun _ => a),
      fun R t ht => p.map_rel R (fun i _ => t i) (fun _ => ht)⟩⟩
  · exact fun h => h.2.2

/-- Lift undecidability of `M_Q → Pol(K_r^h, B)` to `RelaxTemplateSet Q r`. -/
theorem undecidable_relaxTemplateSet_of_complete {Q : RelaxAlg} {r h : ℕ+}
    (hM1 : Nonempty ((relaxMinion Q).Elem 1))
    (hUndec : ¬ ComputablePred (fun B : FinRelStruct (completeSig r h) =>
      HasMinionHom (relaxMinion Q) (polMinion (completeStruct r h).toRelStruct B.toRelStruct))) :
    ¬ ComputablePred (RelaxTemplateSet Q r.val) := by
  intro hDec
  apply undecidable_encodedTemplate_of_complete hM1 hUndec
  exact hDec.of_eq fun T => relaxTemplateSet_iff Q r.val T

/-- `M_AIP(1)` is nonempty (witnessed by `(1)`). -/
theorem aipMinion_elem1_nonempty : Nonempty (aipMinion.Elem 1) :=
  ⟨⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : ℤ) = 1; simp⟩⟩

/-- `M_BLP(1)` is nonempty (witnessed by `(1)`). -/
theorem blpMinion_elem1_nonempty : Nonempty (blpMinion.Elem 1) :=
  ⟨⟨fun _ => 1, fun _ => by norm_num, by change ∑ _ : Fin 1, (1 : ℚ) = 1; simp⟩⟩

/-- `M_{BLP+AIP}(1)` is nonempty (witnessed by `((1), (1))`). -/
theorem blpAipMinion_elem1_nonempty : Nonempty (blpAipMinion.Elem 1) :=
  ⟨⟨⟨fun _ => 1, fun _ => by norm_num, by change ∑ _ : Fin 1, (1 : ℚ) = 1; simp⟩,
    ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : ℤ) = 1; simp⟩,
    fun _ h => by norm_num at h⟩⟩

/-- Uniqueness of `(m, n)` in `2 ^ m * 3 ^ n`. -/
theorem pow2_mul_pow3_inj {m₁ n₁ m₂ n₂ : ℕ} (h : 2 ^ m₁ * 3 ^ n₁ = 2 ^ m₂ * 3 ^ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hodd : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero =>
      simp only [pow_zero, one_mul] at h
      exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) h⟩
    | succ k =>
      exfalso
      have hmod := congrArg (· % 2) h
      have heven : (2 ^ (k + 1) * 3 ^ n₂) % 2 = 0 := by
        rw [pow_succ]; simp [Nat.mul_mod]
      simp only [pow_zero, one_mul, hodd, heven] at hmod
      omega
  | succ k ih =>
    cases m₂ with
    | zero =>
      exfalso
      have hmod := congrArg (· % 2) h
      have heven : (2 ^ (k + 1) * 3 ^ n₁) % 2 = 0 := by
        rw [pow_succ]; simp [Nat.mul_mod]
      simp only [pow_zero, one_mul, hodd, heven] at hmod
      omega
    | succ l =>
      have h' : 2 ^ k * 3 ^ n₁ = 2 ^ l * 3 ^ n₂ := by
        have h2 : 2 * (2 ^ k * 3 ^ n₁) = 2 * (2 ^ l * 3 ^ n₂) := by
          rw [pow_succ, pow_succ] at h
          linarith
        omega
      obtain ⟨hm, hn⟩ := ih h'
      exact ⟨by omega, hn⟩

/-! ### Shared `M_AIP` Coordinate, Sum, and Rigidity Helpers -/

/-- Construct `(a, 1 - a) ∈ M_AIP(2)`. -/
@[expose] def aipElem2 (a : ℤ) : AIPElem 2 where
  val := ![a, 1 - a]
  sum_eq := by change ∑ i : Fin 2, ![a, 1 - a] i = 1; rw [Fin.sum_univ_two]; dsimp; ring

@[simp] theorem aipElem2_val_zero (a : ℤ) : (aipElem2 a).val 0 = a := rfl
@[simp] theorem aipElem2_val_one (a : ℤ) : (aipElem2 a).val 1 = 1 - a := rfl

/-- Construct `(a, b, 1 - a - b) ∈ M_AIP(3)`. -/
@[expose] def aipElem3 (a b : ℤ) : AIPElem 3 where
  val := ![a, b, 1 - a - b]
  sum_eq := by change ∑ i : Fin 3, ![a, b, 1 - a - b] i = 1; rw [Fin.sum_univ_three]; dsimp; ring

@[simp] theorem aipElem3_val_zero (a b : ℤ) : (aipElem3 a b).val 0 = a := rfl
@[simp] theorem aipElem3_val_one (a b : ℤ) : (aipElem3 a b).val 1 = b := rfl
@[simp] theorem aipElem3_val_two (a b : ℤ) : (aipElem3 a b).val 2 = 1 - a - b := rfl

/-- Construct `(a, b, 1, -a - b) ∈ M_AIP(4)`. -/
@[expose] def aipElem4E (a b : ℤ) : AIPElem 4 where
  val := ![a, b, 1, -a - b]
  sum_eq := by change ∑ i : Fin 4, ![a, b, 1, -a - b] i = 1; rw [Fin.sum_univ_four]; dsimp; ring

@[simp] theorem aipElem4E_val_zero (a b : ℤ) : (aipElem4E a b).val 0 = a := rfl
@[simp] theorem aipElem4E_val_one (a b : ℤ) : (aipElem4E a b).val 1 = b := rfl
@[simp] theorem aipElem4E_val_two (a b : ℤ) : (aipElem4E a b).val 2 = 1 := rfl
@[simp] theorem aipElem4E_val_three (a b : ℤ) : (aipElem4E a b).val 3 = -a - b := rfl

/-- Canonical element `(1, 0) ∈ M_AIP(2)`. -/
@[expose] def aipOne2 : AIPElem 2 where
  val := ![1, 0]
  sum_eq := by change ∑ i : Fin 2, (![1, 0] : Fin 2 → ℤ) i = 1; rw [Fin.sum_univ_two]; decide

@[simp] theorem aipOne2_val_zero : aipOne2.val 0 = 1 := rfl
@[simp] theorem aipOne2_val_one : aipOne2.val 1 = 0 := rfl

/-- Sum identity for `AIPElem 2`. -/
theorem aip_sum_2 (x : AIPElem 2) : x.val 0 + x.val 1 = 1 :=
  (Fin.sum_univ_two (f := fun i : Fin 2 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `AIPElem 3`. -/
theorem aip_sum_3 (x : AIPElem 3) : x.val 0 + x.val 1 + x.val 2 = 1 :=
  (Fin.sum_univ_three (f := fun i : Fin 3 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `AIPElem 4`. -/
theorem aip_sum_4 (x : AIPElem 4) : x.val 0 + x.val 1 + x.val 2 + x.val 3 = 1 :=
  (Fin.sum_univ_four (f := fun i : Fin 4 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `AIPElem 5`. -/
theorem aip_sum_5 (x : AIPElem 5) : x.val 0 + x.val 1 + x.val 2 + x.val 3 + x.val 4 = 1 :=
  (Fin.sum_univ_five (f := fun i : Fin 5 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `AIPElem 6`. -/
theorem aip_sum_6 (x : AIPElem 6) :
    x.val 0 + x.val 1 + x.val 2 + x.val 3 + x.val 4 + x.val 5 = 1 :=
  (Fin.sum_univ_six (f := fun i : Fin 6 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Coordinate formula for `aipMinion.minor`. -/
theorem aipMinion_minor_val {n m : ℕ+} (f : AIPElem n) (π : Fin n → Fin m) (i : Fin m) :
    (aipMinion.minor f π).val i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), f.val j :=
  AIPElem.minor_val f π i

/-- Extensionality for `AIPElem 2` via its first coordinate. -/
theorem aipElem2_eq_of_val0 {x y : AIPElem 2} (h : x.val 0 = y.val 0) : x = y := by
  apply AIPElem.ext; funext k
  have hsx := aip_sum_2 x; have hsy := aip_sum_2 y
  fin_cases k
  · exact h
  · change x.val 1 = y.val 1; linarith

/-- Extensionality for `AIPElem 3` via its first two coordinates. -/
theorem aipElem3_eq_of_coords {x y : AIPElem 3}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) : x = y := by
  apply AIPElem.ext; funext k
  have hsx := aip_sum_3 x; have hsy := aip_sum_3 y
  fin_cases k
  · exact h0
  · exact h1
  · change x.val 2 = y.val 2; linarith

/-- Coordinate projection `Fin n → Fin (2 : ℕ+)` isolating coordinate `i` into `0`. -/
@[expose] def projCoord2 {n : ℕ+} (i : Fin n) : Fin n → Fin (2 : ℕ+) :=
  fun j => if j = i then 0 else 1

@[simp] theorem projCoord2_eq_zero_iff {n : ℕ+} (i j : Fin n) :
    projCoord2 i j = 0 ↔ j = i := by
  dsimp only [projCoord2]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 (by decide), fun h0 => (h h0).elim⟩

/-- Value of `aipMinion.minor f (projCoord2 i)` at coordinate `0`. -/
theorem aip_minor_projCoord2_val0 {n : ℕ+} (f : AIPElem n) (i : Fin n) :
    (aipMinion.minor f (projCoord2 i)).val 0 = f.val i := by
  rw [aipMinion_minor_val]
  have hf : Finset.univ.filter (fun j : Fin n => projCoord2 i j = 0) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, projCoord2]
    split_ifs with hj
    · exact ⟨fun _ => hj, fun _ => rfl⟩
    · exact ⟨(fun h => by cases h), fun h => (hj h).elim⟩
  rw [hf, Finset.sum_singleton]

/-- `M_AIP` is rigid: the only minion endomorphism `M_AIP → M_AIP` is the identity
(`main.tex:577`). -/
theorem aipMinion_hom_eq_id (F : MinionHom aipMinion aipMinion) :
    F = MinionHom.id aipMinion := by
  let hval (a : ℤ) : ℤ := (F.toFun (aipElem2 a)).val 0
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  let π10 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![1, 0]
  have h1 : hval 1 = 1 := by
    have hfix : aipMinion.minor (aipElem2 1) π00 = aipElem2 1 := by
      apply aipElem2_eq_of_val0
      rw [aipMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
        ext j; fin_cases j <;> decide
      rw [hf]; exact (aipElem2 1).sum_eq
    let y : AIPElem 2 := F.toFun (aipElem2 1)
    have hF : y.val 0 = (aipMinion.minor y π00).val 0 := by
      have h := congrArg (fun x : AIPElem 2 => x.val 0) (F.map_minor (aipElem2 1) π00)
      rw [hfix] at h; exact h
    rw [aipMinion_minor_val] at hF
    have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
      ext j; fin_cases j <;> decide
    rw [hf] at hF; exact hF.trans y.sum_eq
  have h0 : hval 0 = 0 := by
    have hswap : aipMinion.minor (aipElem2 1) π10 = aipElem2 0 := by
      apply aipElem2_eq_of_val0
      rw [aipMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π10 j = 0) = {1} := by
        ext j; fin_cases j <;> decide
      rw [hf, Finset.sum_singleton]; rfl
    let y : AIPElem 2 := F.toFun (aipElem2 1)
    have hF : hval 0 = (aipMinion.minor y π10).val 0 := by
      have h := congrArg (fun x : AIPElem 2 => x.val 0) (F.map_minor (aipElem2 1) π10)
      rw [hswap] at h; exact h
    rw [aipMinion_minor_val] at hF
    have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π10 j = 0) = {1} := by
      ext j; fin_cases j <;> decide
    rw [hf, Finset.sum_singleton] at hF
    have hsum := aip_sum_2 y
    have hy0 : y.val 0 = 1 := h1
    linarith
  have hadd : ∀ a b : ℤ, hval (a + b) = hval a + hval b := by
    intro a b
    let g : aipMinion.Elem 3 := aipElem3 a b
    let π011 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1]
    let π101 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := ![1, 0, 1]
    let π001 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 1]
    have hf1 : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π011 j = 0) = {0} := by
      ext j; fin_cases j <;> decide
    have hf2 : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π101 j = 0) = {1} := by
      ext j; fin_cases j <;> decide
    have hf3 : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π001 j = 0) = {0, 1} := by
      ext j; fin_cases j <;> decide
    have hval0 : ∀ (x : AIPElem 3),
        (aipMinion.minor x π011).val 0 = x.val 0 ∧
        (aipMinion.minor x π101).val 0 = x.val 1 ∧
        (aipMinion.minor x π001).val 0 = x.val 0 + x.val 1 := fun x =>
      ⟨by rw [aipMinion_minor_val, hf1, Finset.sum_singleton],
       by rw [aipMinion_minor_val, hf2, Finset.sum_singleton],
       by rw [aipMinion_minor_val, hf3, Finset.sum_pair (by decide)]⟩
    have hg1 : aipMinion.minor g π011 = aipElem2 a := aipElem2_eq_of_val0 (hval0 g).1
    have hg2 : aipMinion.minor g π101 = aipElem2 b := aipElem2_eq_of_val0 (hval0 g).2.1
    have hg3 : aipMinion.minor g π001 = aipElem2 (a + b) := aipElem2_eq_of_val0 (hval0 g).2.2
    have hF1 := congrArg (fun x : AIPElem 2 => x.val 0) (F.map_minor g π011)
    have hF2 := congrArg (fun x : AIPElem 2 => x.val 0) (F.map_minor g π101)
    have hF3 := congrArg (fun x : AIPElem 2 => x.val 0) (F.map_minor g π001)
    rw [hg1, (hval0 (F.toFun g)).1] at hF1
    rw [hg2, (hval0 (F.toFun g)).2.1] at hF2
    rw [hg3, (hval0 (F.toFun g)).2.2] at hF3
    dsimp only [hval]; linarith
  have hnat : ∀ n : ℕ, hval n = n := by
    intro n; induction n with
    | zero => simpa using h0
    | succ n ih => push_cast; rw [hadd, ih, h1]
  have hid : ∀ a : ℤ, hval a = a := by
    intro a; cases a with
    | ofNat n => exact hnat n
    | negSucc n =>
      have hsum0 := hadd (Int.negSucc n) (n + 1 : ℕ)
      have hz : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
      rw [hz, h0, hnat (n + 1)] at hsum0; omega
  apply MinionHom.ext; funext n f; apply AIPElem.ext; funext i
  have hmin : aipMinion.minor f (projCoord2 i) = aipElem2 (f.val i) :=
    aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 f i)
  have hF := congrArg (fun x : AIPElem 2 => x.val 0) (F.map_minor f (projCoord2 i))
  erw [hmin, aip_minor_projCoord2_val0] at hF
  exact hF.symm.trans (hid (f.val i))

end Papers.arxiv_2504_04639
