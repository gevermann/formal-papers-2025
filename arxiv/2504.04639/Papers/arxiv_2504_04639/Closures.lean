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

public import Papers.arxiv_2504_04639.MinorConditions
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FinEnum

/-!
# Minion Closures, Rank, Complete Structures, and Polymorphism Representation

This module formalizes Section 6 ("Minion Closures") of Larrauri (`arXiv:2504.04639`,
`main.tex:966-1118`):

- Minion rank (`HasRankAtMost`), **Lemma `le:rank`** (`minor_eq_of_le_rank`), and
  **Lemma `le:rank_exponential_minion`** (`expMinion_hasRankAtMost`).
- `m`-ary systems of `k`-ary minors (`MinorSystem`) and the `h`-dimensional closure `M^(h)`
  (`minionClosure`).
- **Proposition `th:closure_equivalent`** (`minionClosure_partialIso`: partial isomorphism
  `M ⇀^h M^(h)`).
- **Proposition `th:minion_closure_univ_property`** (`hasPartialMinionHom_iff_hasMinionHom_closure`:
  `M ⇀^h N ↔ M → N^(h)`).
- Complete structures `K_r^h` (`completeSig`, `completeStruct`) and
  **Theorem `th:minion_to_template`** (`minionClosure_iso_pol_completeStruct`:
  `M^(h) ≅ Pol(K_r^h, F_M(K_r^h))` for any minion `M` of rank `≤ r ≤ h`), plus finite
  representation of `F_M(K_r^h)` (`freeCompleteFinStruct`) when `M` is locally finite.
-/

public section

namespace Papers.arxiv_2504_04639

/-! ### Rank of a Minion (`main.tex:975-1021`) -/

/-- Existence of a section-retraction pair `α : Fin r → Fin h`, `β : Fin h → Fin r` with
`β ∘ α = id` whenever `r ≤ h` (`r, h : ℕ+`). -/
theorem exists_section_retraction {r h : ℕ+} (hrh : r ≤ h) :
    ∃ (α : Fin r → Fin h) (β : Fin h → Fin r), β ∘ α = id := by
  refine ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hrh⟩,
    fun j => if hj : j.val < r then ⟨j.val, hj⟩ else ⟨0, r.pos⟩, ?_⟩
  funext i
  simp [i.isLt]

/-- **Lemma `le:rank`** (`main.tex:978-990`): If `r ≤ h` and `f^π = g^π` for all
`π : Fin n → Fin h`, then `f^π = g^π` for all `π : Fin n → Fin r`. -/
theorem minor_eq_of_le {M : Minion} {n r h : ℕ+} (hrh : r ≤ h) {f g : M.Elem n}
    (heq : ∀ π : Fin n → Fin h, M.minor f π = M.minor g π) :
    ∀ π : Fin n → Fin r, M.minor f π = M.minor g π := by
  obtain ⟨α, β, hβα⟩ := exists_section_retraction hrh
  intro π
  have h1 : π = β ∘ (α ∘ π) := by
    funext x
    exact (congrFun hβα (π x)).symm
  calc M.minor f π = M.minor f (β ∘ (α ∘ π)) := by rw [← h1]
    _ = M.minor (M.minor f (α ∘ π)) β := M.minor_comp f β (α ∘ π)
    _ = M.minor (M.minor g (α ∘ π)) β := by rw [heq (α ∘ π)]
    _ = M.minor g (β ∘ (α ∘ π)) := (M.minor_comp g β (α ∘ π)).symm
    _ = M.minor g π := by rw [← h1]

/-- A minion `M` has rank at most `r` if equality of all `r`-ary minors implies equality
(`main.tex:975-976`). -/
def HasRankAtMost (M : Minion) (r : ℕ+) : Prop :=
  ∀ {n : ℕ+} (f g : M.Elem n), (∀ π : Fin n → Fin r, M.minor f π = M.minor g π) → f = g

/-- Monotonicity of rank bounds: `rank(M) ≤ r ≤ h → rank(M) ≤ h`. -/
theorem HasRankAtMost.mono {M : Minion} {r h : ℕ+} (hM : HasRankAtMost M r) (hrh : r ≤ h) :
    HasRankAtMost M h :=
  fun f g heq => hM f g (minor_eq_of_le hrh heq)

/-- Every polymorphism minion `Pol(A, B)` with `|A| = r > 0` has rank at most `r`
(`main.tex:976`). -/
theorem polMinion_hasRankAtMost {sig : RelSig} {r : ℕ+} (A : RelStruct sig) (B : RelStruct sig)
    (e : A.Dom ≃ Fin r) : HasRankAtMost (polMinion A B) r := by
  intro n f g hfg
  apply RelHom.ext
  funext a
  have ha : (fun x => e.symm ((e ∘ a) x)) = a := funext fun x => e.symm_apply_apply (a x)
  have h : f.toFun (fun x => e.symm ((e ∘ a) x)) = g.toFun (fun x => e.symm ((e ∘ a) x)) :=
    congrFun (congrArg RelHom.toFun (hfg (e ∘ a))) e.symm.toFun
  exact (congrArg f.toFun ha.symm).trans (h.trans (congrArg g.toFun ha))

/-- **Lemma `le:rank_exponential_minion`** (`main.tex:992-1021`):
If `r ≥ ar(Q)` for all `Q ∈ D` and `r ≥ ar(U^I)`, then `T^{I/D}` has rank at most `r`. -/
theorem expMinion_hasRankAtMost {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {T : RelStruct sig} {r : ℕ+}
    (hD : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hU : I.dom.ar ≤ r) :
    HasRankAtMost (expMinion (I.quot D) T) r := by
  -- First show `M / D` has rank at most `r`.
  have hQrank : HasRankAtMost (quotMinion D) r := by
    intro n q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun f g hfg => ?_) hq
    refine Quotient.sound fun k π => ?_
    obtain ⟨α, β, hβα⟩ := exists_section_retraction (hD k)
    have hα : descEquiv D (M.minor f (α ∘ π)) (M.minor g (α ∘ π)) :=
      (quotMk_eq_iff D).mp (hfg (α ∘ π))
    have h1 : descEquiv D (M.minor (M.minor f (α ∘ π)) β) (M.minor (M.minor g (α ∘ π)) β) :=
      descEquiv_minor D hα β
    have hcomp : β ∘ (α ∘ π) = π := by
      funext x; exact congrFun hβα (π x)
    rw [← M.minor_comp, ← M.minor_comp, hcomp] at h1
    have h2 := h1 k id
    rw [M.minor_id, M.minor_id] at h2
    exact h2
  intro n e₁ e₂ he
  have hbase : e₁.base = e₂.base :=
    hQrank e₁.base e₂.base fun π => congrArg ExpElem.base (he π)
  cases e₁ with
  | mk b₁ s₁ =>
    cases e₂ with
    | mk b₂ s₂ =>
      dsimp only at hbase
      subst hbase
      congr 1
      apply RelHom.ext
      funext σ
      obtain ⟨α, β, hβα⟩ := exists_section_retraction hU
      let α' : Fin (I.quot D).dom.ar → Fin r := α
      let β' : Fin r → Fin (I.quot D).dom.ar := β
      have hcomp : β' ∘ (α' ∘ σ.val) = σ.val := by
        funext x; exact congrFun hβα (σ.val x)
      have hstep := he (α' ∘ σ.val)
      have hsec : ∀ (x y : ExpElem (I.quot D) T r), x = y →
          ∀ (h1 : (quotMinion D).minor x.base β' ∈ (I.quot D).dom.pred)
            (h2 : (quotMinion D).minor y.base β' ∈ (I.quot D).dom.pred),
            x.sec ⟨β', h1⟩ = y.sec ⟨β', h2⟩ := by
        rintro x _ rfl h1 h2; rfl
      have hβ : (quotMinion D).minor ((quotMinion D).minor b₁ (α' ∘ σ.val)) β' ∈
          (I.quot D).dom.pred := by
        rw [← (quotMinion D).minor_comp, hcomp]; exact σ.2
      have hres := hsec _ _ hstep hβ hβ
      have hsub : (⟨β' ∘ (α' ∘ σ.val),
          Eq.mpr (congrArg (fun π => (quotMinion D).minor b₁ π ∈ (I.quot D).dom.pred) hcomp) σ.2⟩ :
          (localStruct (I.quot D) b₁).Dom) = σ := Subtype.ext hcomp
      change s₁.toFun ⟨β' ∘ (α' ∘ σ.val), _⟩ = s₂.toFun ⟨β' ∘ (α' ∘ σ.val), _⟩ at hres
      exact (congrArg s₁.toFun hsub.symm).trans (hres.trans (congrArg s₂.toFun hsub))

/-! ### Systems of Minors and the `h`-Dimensional Closure `M^(h)` (`main.tex:1023-1067`) -/

/-- An `m`-ary system of `k`-ary minors over a minion `M` (`main.tex:1023`). -/
@[ext] structure MinorSystem (M : Minion) (k m : ℕ+) where
  /-- Assignment of a `k`-ary element to each map `Fin m → Fin k`. -/
  toFun : (Fin m → Fin k) → M.Elem k
  /-- Compatibility with post-composition: `ζ(σ ∘ π) = ζ(π)^σ`. -/
  compat : ∀ (π : Fin m → Fin k) (σ : Fin k → Fin k),
    toFun (σ ∘ π) = M.minor (toFun π) σ

/-- The `h`-dimensional closure `M^(h)` of a minion `M` (`main.tex:1025`). -/
@[expose] def minionClosure (M : Minion) (h : ℕ+) : Minion where
  Elem m := MinorSystem M h m
  minor ζ σ :=
    { toFun := fun π => ζ.toFun (π ∘ σ)
      compat := fun π τ => ζ.compat (π ∘ σ) τ }
  minor_id ζ := by ext π; rfl
  minor_comp ζ σ₁ σ₂ := by ext π; rfl

/-- **Proposition `th:closure_equivalent`** (`main.tex:1036-1049`):
There is a partial minion isomorphism `M ⇀^h M^(h)` up to arity `h`. -/
def minionClosure_partialIso (M : Minion) (h : ℕ+) :
    PartialMinionIso M (minionClosure M h) h where
  toEquiv {n} hn :=
    let α : Fin n → Fin h := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
    let β : Fin h → Fin n := fun j => if hj : j.val < n then ⟨j.val, hj⟩ else ⟨0, n.pos⟩
    have hβα : β ∘ α = id := funext fun i => by simp [α, β, i.isLt]
    { toFun := fun f =>
        { toFun := fun π => M.minor f π
          compat := fun π σ => M.minor_comp f σ π }
      invFun := fun ζ => M.minor (ζ.toFun α) β
      left_inv := fun f => by
        dsimp only
        rw [← M.minor_comp, hβα, M.minor_id]
      right_inv := fun ζ => by
        apply MinorSystem.ext
        funext π
        dsimp only
        have hcomp : π ∘ β ∘ α = π := by
          funext x; exact congrArg π (congrFun hβα x)
        rw [← M.minor_comp]
        have := ζ.compat α (π ∘ β)
        simpa [Function.comp_assoc, hcomp] using this.symm }
  map_minor {n m} hn hm f π := by
    apply MinorSystem.ext
    funext σ
    exact (M.minor_comp f σ π).symm

/-- **Proposition `th:minion_closure_univ_property`** (`main.tex:1054-1067`):
`M ⇀^h N` if and only if `M → N^(h)`. -/
theorem hasPartialMinionHom_iff_hasMinionHom_closure (M N : Minion) (h : ℕ+) :
    HasPartialMinionHom M N h ↔ HasMinionHom M (minionClosure N h) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨{
      toFun := fun {n} f =>
        { toFun := fun π => F.toFun le_rfl (M.minor f π)
          compat := fun π σ => by
            rw [← F.map_minor le_rfl le_rfl, M.minor_comp] }
      map_minor := fun f π => by
        apply MinorSystem.ext
        funext σ
        change F.toFun le_rfl (M.minor (M.minor f π) σ) = F.toFun le_rfl (M.minor f (σ ∘ π))
        rw [M.minor_comp] }⟩
  · rintro ⟨F⟩
    exact ⟨(minionClosure_partialIso N h).symm.toPartialHom.comp (F.toPartial h)⟩

/-! ### Complete Structures `K_r^h` and Theorem `th:minion_to_template` (`main.tex:1072-1118`) -/

/-- The single-relation signature of the complete structure `K_r^h`, carrying one relation symbol
of arity `r^h` (`main.tex:1072`). -/
@[expose] def completeSig (r h : ℕ+) : RelSig where
  Sym := Unit
  ar _ := pnatOfPos ((r : ℕ) ^ (h : ℕ)) (pow_pos r.pos _)
  instFinEnum := FinEnum.punit
  instDecEq := inferInstance

/-- The unique relation symbol of `completeSig r h`. -/
@[expose] def completeSym (r h : ℕ+) : (completeSig r h).Sym := Unit.unit

/-- Canonical enumeration of all maps `Fin h → Fin r` as
`Fin ((completeSig r h).ar (completeSym r h))`. -/
noncomputable def finFunEquivPow (r h : ℕ+) :
    (Fin h → Fin r) ≃ Fin ((completeSig r h).ar (completeSym r h)) :=
  (Fintype.equivFin (Fin h → Fin r)).trans <|
    Fin.castOrderIso (by simp [completeSig, completeSym, Fintype.card_fin]) |>.toEquiv

/-- The complete structure `K_r^h` on universe `Fin r`, whose single `r^h`-ary relation consists
of the `h` evaluation tuples `π ↦ π i` for `i : Fin h` (`main.tex:1072`). -/
@[expose] noncomputable def completeStruct (r h : ℕ+) : FinRelStruct (completeSig r h) where
  size := r
  rels _ := (List.finRange h).map fun i => fun idx =>
    ((finFunEquivPow r h).symm idx) i

theorem completeStruct_size (r h : ℕ+) : (completeStruct r h).size = r := rfl

theorem completeStruct_rel_length (r h : ℕ+) :
    ((completeStruct r h).rels (completeSym r h)).length = h := by
  simp [completeStruct]

theorem completeStruct_rel_getElem (r h : ℕ+) (i : Fin h)
    (idx : Fin ((completeSig r h).ar (completeSym r h))) :
    (((completeStruct r h).rels (completeSym r h))[i.val]'(by simp [completeStruct])) idx =
      ((finFunEquivPow r h).symm idx) i := by
  have h1 : (((List.finRange h).map fun (j : Fin h)
      (k : Fin ((completeSig r h).ar (completeSym r h))) =>
        ((finFunEquivPow r h).symm k) j)[i.val]'(by simp)) =
      fun k => ((finFunEquivPow r h).symm k) i := by
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  exact congrFun h1 idx

private theorem minor_cast_pnat {M : Minion} {n₁ n₂ m : ℕ+} (heq : n₁ = n₂)
    (g : M.Elem n₁) (π : Fin n₂ → Fin m) :
    M.minor (cast (congrArg M.Elem heq) g) π =
      M.minor g (fun k : Fin n₁ =>
        π ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (congrArg PNat.val heq)⟩) := by
  subst heq
  rfl

private theorem cast_minor_pnat {M : Minion} {k m₁ m₂ : ℕ+} (heq : m₁ = m₂)
    (g : M.Elem k) (π : Fin k → Fin m₁) :
    cast (congrArg M.Elem heq) (M.minor g π) =
      M.minor g (fun i : Fin k => ⟨(π i).val, Nat.lt_of_lt_of_eq (π i).isLt
        (congrArg PNat.val heq)⟩) := by
  subst heq
  rfl

/-- **Theorem `th:minion_to_template`** (`main.tex:1077-1118`):
If a minion `M` has rank at most `r` and `r ≤ h`, then `M^(h) ≅ Pol(K_r^h, F_M(K_r^h))`. -/
noncomputable def minionClosure_iso_pol_completeStruct {M : Minion} {r h : ℕ+}
    (hM : HasRankAtMost M r) (hrh : r ≤ h) :
    MinionIso (minionClosure M h)
      (polMinion (completeStruct r h).toRelStruct (freeStruct M (completeStruct r h))) := by
  let A := completeStruct r h
  let F := freeStruct M A
  let R0 : (completeSig r h).Sym := completeSym r h
  have hA : 0 < A.size := r.pos
  have hR : 0 < (A.rels R0).length := by rw [completeStruct_rel_length]; exact h.pos
  have hAsz : pnatOfPos A.size hA = r := PNat.eq rfl
  have hRlen : pnatOfPos (A.rels R0).length hR = h := PNat.eq (completeStruct_rel_length r h)
  have hAsz_val : (pnatOfPos A.size hA : ℕ) = (r : ℕ) := rfl
  have hRlen_val : (pnatOfPos (A.rels R0).length hR : ℕ) = (h : ℕ) :=
    completeStruct_rel_length r h
  let eDom : F.Dom ≃ M.Elem r :=
    (freeStructDomEquiv M hA).trans (Equiv.cast (congrArg M.Elem hAsz))
  -- Helper: a tuple `t : Fin (r^h) → F.Dom` lies in `R^F` iff it arises from some `g ∈ M(h)`
  have hmem_F : ∀ t : Fin ((completeSig r h).ar R0) → F.Dom,
      t ∈ F.Rel R0 ↔ ∃ g : M.Elem h, ∀ π : Fin h → Fin r,
        eDom (t (finFunEquivPow r h π)) = M.minor g π := by
    intro t
    rw [freeStruct_mem_rel_iff M hA R0 t]
    constructor
    · rintro ⟨_, g, hg⟩
      let g' : M.Elem h := cast (congrArg M.Elem hRlen) g
      refine ⟨g', fun π => ?_⟩
      have hi := hg (finFunEquivPow r h π)
      have he : eDom (t (finFunEquivPow r h π)) =
          cast (congrArg M.Elem hAsz) (freeStructDomEquiv M hA (t (finFunEquivPow r h π))) := rfl
      have h1 : cast (congrArg M.Elem hAsz) (freeStructDomEquiv M hA (t (finFunEquivPow r h π))) =
          M.minor g (fun k => ⟨(((A.rels R0)[k.val]'k.isLt)
            (finFunEquivPow r h π)).val,
            Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) (finFunEquivPow r h π)).isLt
              hAsz_val⟩) :=
        (congrArg (cast (congrArg M.Elem hAsz)) hi).trans (cast_minor_pnat hAsz g _)
      have h2 : M.minor g' π =
          M.minor g (fun k => π ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hRlen_val⟩) :=
        minor_cast_pnat hRlen g π
      refine he.trans (h1.trans ((congrArg (M.minor g) ?_).trans h2.symm))
      funext k
      apply Fin.ext
      have hlt : k.val < h := Nat.lt_of_lt_of_eq k.isLt hRlen_val
      have hget := completeStruct_rel_getElem r h ⟨k.val, hlt⟩ (finFunEquivPow r h π)
      have hget' : (((A.rels R0)[k.val]'k.isLt) (finFunEquivPow r h π)).val =
          (((finFunEquivPow r h).symm (finFunEquivPow r h π)) ⟨k.val, hlt⟩).val :=
        congrArg Fin.val hget
      rw [Equiv.symm_apply_apply] at hget'
      exact hget'
    · rintro ⟨g, hg⟩
      let g' : M.Elem (pnatOfPos (A.rels R0).length hR) := cast (congrArg M.Elem hRlen.symm) g
      refine ⟨hR, g', fun idx => ?_⟩
      apply (Equiv.cast (congrArg M.Elem hAsz)).injective
      change eDom (t idx) = cast (congrArg M.Elem hAsz) (M.minor g' fun k => (A.rels R0)[k.val] idx)
      have h1 := hg ((finFunEquivPow r h).symm idx)
      rw [(finFunEquivPow r h).apply_symm_apply] at h1
      have h2 : cast (congrArg M.Elem hAsz) (M.minor g' fun k => (A.rels R0)[k.val] idx) =
          M.minor g' (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
            Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) :=
        cast_minor_pnat hAsz g' _
      have h3 : M.minor g' (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
          Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) =
          M.minor g (fun k => ⟨(((A.rels R0)[k.val]'(Nat.lt_of_lt_of_eq k.isLt hRlen_val.symm))
            idx).val,
            Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'(Nat.lt_of_lt_of_eq k.isLt hRlen_val.symm))
              idx).isLt hAsz_val⟩) :=
        minor_cast_pnat hRlen.symm g _
      refine h1.trans ((congrArg (M.minor g) ?_).trans (h2.trans h3).symm)
      funext k
      apply Fin.ext
      exact (congrArg Fin.val (completeStruct_rel_getElem r h k idx)).symm
  let α : Fin r → Fin h := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hrh⟩
  let β : Fin h → Fin r := fun j => if hj : j.val < r then ⟨j.val, hj⟩ else ⟨0, r.pos⟩
  have hβα : β ∘ α = id := funext fun i => by simp [α, β, i.isLt]
  -- Forward map `Φ : M^(h) → Pol(K_r^h, F_M(K_r^h))`
  let toPol : ∀ {n : ℕ+}, MinorSystem M h n → RelHom (A.toRelStruct.pow n) F := fun {n} ζ =>
    { toFun := fun τ =>
        let τ' : Fin n → Fin r := τ
        eDom.symm (M.minor (ζ.toFun (α ∘ τ')) β)
      map_rel := fun R t ht => by
        have hReq : R = R0 := by cases R; rfl
        subst hReq
        have hidx : ∀ j : Fin n, ∃ i : Fin h,
            ∀ idx : Fin ((completeSig r h).ar R0),
              t idx j = ((finFunEquivPow r h).symm idx) i := fun j => by
          obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp (ht j)
          have hk' : k < h := Nat.lt_of_lt_of_eq hk (completeStruct_rel_length r h)
          refine ⟨⟨k, hk'⟩, fun idx => ?_⟩
          have h1 := congrFun htk idx
          have h2 := completeStruct_rel_getElem r h ⟨k, hk'⟩ idx
          exact h1.symm.trans h2
        choose τ' hτ' using hidx
        rw [hmem_F]
        refine ⟨ζ.toFun τ', fun π => ?_⟩
        change eDom (eDom.symm (M.minor (ζ.toFun (α ∘ fun j => t (finFunEquivPow r h π) j)) β)) =
          M.minor (ζ.toFun τ') π
        rw [eDom.apply_symm_apply]
        have hrow : (fun j => t (finFunEquivPow r h π) j) = π ∘ τ' := by
          funext j
          have htj := hτ' j (finFunEquivPow r h π)
          rw [Equiv.symm_apply_apply] at htj
          exact htj
        rw [hrow]
        have hcomp : α ∘ (π ∘ τ') = (α ∘ π) ∘ τ' := rfl
        rw [hcomp, ζ.compat τ' (α ∘ π), ← M.minor_comp]
        have hβαπ : β ∘ (α ∘ π) = π := by
          funext x; exact congrFun hβα (π x)
        rw [hβαπ] }
  -- Backward map `Ψ : Pol(K_r^h, F_M(K_r^h)) → M^(h)`
  have hexists : ∀ {n : ℕ+} (p : RelHom (A.toRelStruct.pow n) F) (σ : Fin n → Fin h),
      ∃ g : M.Elem h, ∀ π : Fin h → Fin r, eDom (p.toFun (π ∘ σ)) = M.minor g π := by
    intro n p σ
    have hrel : (fun idx j => ((finFunEquivPow r h).symm idx) (σ j)) ∈
        (A.toRelStruct.pow n).Rel R0 := fun j =>
      List.mem_iff_getElem.mpr
        ⟨(σ j).val, Nat.lt_of_lt_of_eq (σ j).isLt (completeStruct_rel_length r h).symm,
          funext fun idx => completeStruct_rel_getElem r h (σ j) idx⟩
    have hFp := p.map_rel R0 _ hrel
    rw [hmem_F] at hFp
    obtain ⟨g, hg⟩ := hFp
    refine ⟨g, fun π => ?_⟩
    have h1 := hg π
    have heq_row : (fun j => ((finFunEquivPow r h).symm (finFunEquivPow r h π)) (σ j)) =
        π ∘ σ := by
      funext j
      rw [Equiv.symm_apply_apply]
      rfl
    exact (congrArg (fun x => eDom (p.toFun x)) heq_row.symm).trans h1
  let pStar {n : ℕ+} (p : RelHom (A.toRelStruct.pow n) F) (σ : Fin n → Fin h) : M.Elem h :=
    (hexists p σ).choose
  have hpStar : ∀ {n : ℕ+} (p : RelHom (A.toRelStruct.pow n) F) (σ : Fin n → Fin h)
      (π : Fin h → Fin r), eDom (p.toFun (π ∘ σ)) = M.minor (pStar p σ) π :=
    fun p σ => (hexists p σ).choose_spec
  let ofPol : ∀ {n : ℕ+}, RelHom (A.toRelStruct.pow n) F → MinorSystem M h n := fun {n} p =>
    { toFun := pStar p
      compat := fun σ γ => by
        apply hM
        intro π
        rw [← hpStar p (γ ∘ σ) π, ← M.minor_comp, ← hpStar p σ (π ∘ γ)]
        rfl }
  refine
    { toEquiv := fun {n} =>
        { toFun := toPol
          invFun := ofPol
          left_inv := fun ζ => by
            let ζ' : MinorSystem M h n := ζ
            apply MinorSystem.ext
            funext σ
            apply hM
            intro π
            change M.minor (pStar (toPol ζ') σ) π = M.minor (ζ'.toFun σ) π
            rw [← hpStar (toPol ζ') σ π]
            change eDom (eDom.symm (M.minor (ζ'.toFun (α ∘ (π ∘ σ))) β)) = M.minor (ζ'.toFun σ) π
            rw [eDom.apply_symm_apply]
            have hcomp : α ∘ (π ∘ σ) = (α ∘ π) ∘ σ := rfl
            rw [hcomp, ζ'.compat σ (α ∘ π), ← M.minor_comp]
            have hβαπ : β ∘ (α ∘ π) = π := by
              funext x; exact congrFun hβα (π x)
            rw [hβαπ]
          right_inv := fun p => by
            let p' : RelHom (A.toRelStruct.pow n) F := p
            apply RelHom.ext
            funext τ
            apply eDom.injective
            let τ' : Fin n → Fin r := τ
            change eDom (eDom.symm (M.minor (pStar p' (α ∘ τ')) β)) = eDom (p'.toFun τ')
            rw [eDom.apply_symm_apply, ← hpStar p' (α ∘ τ') β]
            have hβατ : β ∘ (α ∘ τ') = τ' := by
              funext x; exact congrFun hβα (τ' x)
            exact congrArg (fun x => eDom (p'.toFun x)) hβατ }
      map_minor := fun {n m} ζ γ => by
        apply RelHom.ext
        funext τ
        rfl }

/-- Given a locally finite minion `M` and `r, h : ℕ+`, produce a concrete `FinRelStruct`
isomorphic to `freeStruct M (completeStruct r h)` (using a `Fintype` enumeration of `M.Elem r`). -/
noncomputable def freeCompleteFinStruct (M : Minion) (hM : M.IsLocallyFinite) (r h : ℕ+) :
    FinRelStruct (completeSig r h) := by
  let _ : Fintype (M.Elem r) := @Fintype.ofFinite (M.Elem r) (hM r)
  let _ : Fintype (M.Elem h) := @Fintype.ofFinite (M.Elem h) (hM h)
  let e := Fintype.equivFin (M.Elem r)
  exact
    { size := Fintype.card (M.Elem r)
      rels := fun _ =>
        Finset.univ.toList.map fun g : M.Elem h =>
          fun idx : Fin ((completeSig r h).ar (completeSym r h)) =>
            e (M.minor g ((finFunEquivPow r h).symm idx)) }

/-- The finite structure `freeCompleteFinStruct M hM r h` is isomorphic to
`freeStruct M (completeStruct r h)`. -/
noncomputable def freeCompleteFinStruct_iso (M : Minion) (hM : M.IsLocallyFinite) (r h : ℕ+) :
    RelIso (freeCompleteFinStruct M hM r h).toRelStruct
      (freeStruct M (completeStruct r h)) := by
  let _ : Fintype (M.Elem r) := @Fintype.ofFinite (M.Elem r) (hM r)
  let _ : Fintype (M.Elem h) := @Fintype.ofFinite (M.Elem h) (hM h)
  let A := completeStruct r h
  let R0 : (completeSig r h).Sym := completeSym r h
  have hA : 0 < A.size := r.pos
  have hR : 0 < (A.rels R0).length := by rw [completeStruct_rel_length]; exact h.pos
  have hAsz : pnatOfPos A.size hA = r := PNat.eq rfl
  have hRlen : pnatOfPos (A.rels R0).length hR = h := PNat.eq (completeStruct_rel_length r h)
  have hAsz_val : (pnatOfPos A.size hA : ℕ) = (r : ℕ) := rfl
  have hRlen_val : (pnatOfPos (A.rels R0).length hR : ℕ) = (h : ℕ) :=
    completeStruct_rel_length r h
  let e : M.Elem r ≃ Fin (Fintype.card (M.Elem r)) := Fintype.equivFin (M.Elem r)
  let eDom : (freeStruct M A).Dom ≃ M.Elem r :=
    (freeStructDomEquiv M hA).trans (Equiv.cast (congrArg M.Elem hAsz))
  refine
    { toEquiv := e.symm.trans eDom.symm
      map_rel_iff := fun R t => ?_ }
  have hReq : R = R0 := by cases R; rfl
  subst hReq
  change (eDom.symm ∘ e.symm ∘ t) ∈ (freeStruct M A).Rel R0 ↔
    t ∈ (freeCompleteFinStruct M hM r h).rels R0
  rw [freeStruct_mem_rel_iff M hA R0]
  constructor
  · rintro ⟨_, g, hg⟩
    let g' : M.Elem h := cast (congrArg M.Elem hRlen) g
    refine List.mem_map.mpr ⟨g', Finset.mem_toList.mpr (Finset.mem_univ g'), ?_⟩
    funext idx
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have hi := hg idx
    have he : e.symm (t idx) =
        cast (congrArg M.Elem hAsz) (freeStructDomEquiv M hA ((eDom.symm ∘ e.symm ∘ t) idx)) := by
      change e.symm (t idx) = eDom (eDom.symm (e.symm (t idx)))
      rw [eDom.apply_symm_apply]
    have h1 : cast (congrArg M.Elem hAsz)
        (freeStructDomEquiv M hA ((eDom.symm ∘ e.symm ∘ t) idx)) =
        M.minor g (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
          Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) :=
      (congrArg (cast (congrArg M.Elem hAsz)) hi).trans (cast_minor_pnat hAsz g _)
    have h2 : M.minor g' ((finFunEquivPow r h).symm idx) =
        M.minor g (fun k => ((finFunEquivPow r h).symm idx)
          ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hRlen_val⟩) :=
      minor_cast_pnat hRlen g _
    refine h2.trans ((congrArg (M.minor g) ?_).trans (he.trans h1).symm)
    funext k
    apply Fin.ext
    have hlt : k.val < h := Nat.lt_of_lt_of_eq k.isLt hRlen_val
    exact (congrArg Fin.val (completeStruct_rel_getElem r h ⟨k.val, hlt⟩ idx)).symm
  · intro ht
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ht
    let g' : M.Elem (pnatOfPos (A.rels R0).length hR) := cast (congrArg M.Elem hRlen.symm) g
    refine ⟨hR, g', fun idx => ?_⟩
    apply (Equiv.cast (congrArg M.Elem hAsz)).injective
    change eDom (eDom.symm (e.symm (e (M.minor g ((finFunEquivPow r h).symm idx))))) =
      cast (congrArg M.Elem hAsz) (M.minor g' fun k => (A.rels R0)[k.val] idx)
    rw [eDom.apply_symm_apply, e.symm_apply_apply]
    have h2 : cast (congrArg M.Elem hAsz) (M.minor g' fun k => (A.rels R0)[k.val] idx) =
        M.minor g' (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
          Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) :=
      cast_minor_pnat hAsz g' _
    have h3 : M.minor g' (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
        Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) =
        M.minor g (fun k => ⟨(((A.rels R0)[k.val]'(Nat.lt_of_lt_of_eq k.isLt hRlen_val.symm))
          idx).val,
          Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'(Nat.lt_of_lt_of_eq k.isLt hRlen_val.symm))
            idx).isLt hAsz_val⟩) :=
      minor_cast_pnat hRlen.symm g _
    refine (congrArg (M.minor g) ?_).trans (h2.trans h3).symm
    funext k
    apply Fin.ext
    exact (congrArg Fin.val (completeStruct_rel_getElem r h k idx)).symm

/-- Isomorphic target structures induce isomorphic polymorphism minions. -/
def polMinion_iso_of_relIso {sig : RelSig} {A B C : RelStruct sig} (e : RelIso B C) :
    MinionIso (polMinion A B) (polMinion A C) where
  toEquiv :=
    { toFun := fun f =>
        { toFun := e.toEquiv ∘ f.toFun
          map_rel := fun R t ht => (e.map_rel_iff R (f.toFun ∘ t)).mpr (f.map_rel R t ht) }
      invFun := fun g =>
        { toFun := e.toEquiv.symm ∘ g.toFun
          map_rel := fun R t ht =>
            (e.map_rel_iff R (e.toEquiv.symm ∘ g.toFun ∘ t)).mp (by
              have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ g.toFun ∘ t) = g.toFun ∘ t := by
                funext i; exact e.toEquiv.apply_symm_apply _
              rw [hcomp]
              exact g.map_rel R t ht) }
      left_inv := fun f => by
        apply RelHom.ext; funext a; exact e.toEquiv.symm_apply_apply (f.toFun a)
      right_inv := fun g => by
        apply RelHom.ext; funext a; exact e.toEquiv.apply_symm_apply (g.toFun a) }
  map_minor _ _ := by apply RelHom.ext; funext a; rfl

/-- Finite-template corollary of **Theorem `th:minion_to_template`**: for locally finite `M` of
rank `≤ r ≤ h`, `M^(h) ≅ Pol(K_r^h, B)` where `B = freeCompleteFinStruct M hM r h` is finite. -/
noncomputable def minionClosure_iso_pol_finTemplate {M : Minion} (hMfin : M.IsLocallyFinite)
    {r h : ℕ+} (hMrank : HasRankAtMost M r) (hrh : r ≤ h) :
    MinionIso (minionClosure M h)
      (polMinion (completeStruct r h).toRelStruct
        (freeCompleteFinStruct M hMfin r h).toRelStruct) :=
  let e1 := minionClosure_iso_pol_completeStruct hMrank hrh
  let e2 := polMinion_iso_of_relIso (A := (completeStruct r h).toRelStruct)
    (freeCompleteFinStruct_iso M hMfin r h).symm
  { toEquiv := e1.toEquiv.trans e2.toEquiv
    map_minor := fun f π => by
      change e2.toEquiv (e1.toEquiv ((minionClosure M h).minor f π)) = _
      rw [e1.map_minor, e2.map_minor]
      rfl }

end Papers.arxiv_2504_04639
