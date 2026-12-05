module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.TypedProofs

/-!
# The Small Substitution `σ*`, Simulation, and Size Bound

This module formalizes Section 3.3 (`main.tex:647–753`) of R Ramanujam, Vaishnavi Sundararajan,
and S P Suresh, *Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.smallSubst`, `smallSubstLiteral`: the small substitution `σ*`
  (`def:vintsub`, `main.tex:648–650`) built from repaired `zap` and literal `zapLiteral`.

## Main results

* `Papers.arxiv_2506_24072.lem_sigmastart_zapt`, `lem_sigmastart_zapt_literal`:
  Lemma `lem:sigmastart-zapt` (`main.tex:652–697`).
* `Papers.arxiv_2506_24072.thm_simulate`, `smallSubst_isAttackOfSessions`:
  Theorem `thm:simulate` (`main.tex:699–724`) and preservation of `K`-bounded attacks.
* `Papers.arxiv_2506_24072.lem_stzapnfintsub`: Lemma `lem:stzapnfintsub` (`main.tex:728–743`)
  under repaired `zap`.
* `Papers.arxiv_2506_24072.thm_vintsub_small`, `subterms_nf_constSet_smallSubst_card_le`,
  `names_smallSubst_subset`: Theorem `thm:vintsub-small` (`main.tex:745–753`) and name bounds.

Compiling counterexamples to literal `zapLiteral` and non-vacuity witnesses live in
`Papers.arxiv_2506_24072.SmallSubstWitnesses`.
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

section SmallSubst
variable {V : Type u} {N : Type v} {K : Type w}
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

/-! ### Definition `def:vintsub` (`main.tex:648–650`) -/

/-- Repaired small substitution `σ*` (`def:vintsub`, `main.tex:648–650`): `dom(σ*) = dom(σ)` and
`σ*(x) = zap(σ(x))` for all `x ∈ dom(σ)`. -/
def smallSubst (zero : N) (Tset : Finset (Term V N K)) (σ : Subst V N K) : Subst V N K :=
  Subst.ofFun σ.dom (fun x => zap zero Tset (σ.toFun x))

/-- Literal small substitution `σ*` built from literal `zapLiteral`. -/
def smallSubstLiteral (zero : N) (Tset : Finset (Term V N K)) (σ : Subst V N K) : Subst V N K :=
  Subst.ofFun σ.dom (fun x => zapLiteral zero Tset (σ.toFun x))

@[simp] theorem smallSubst_dom (zero : N) (Tset : Finset (Term V N K)) (σ : Subst V N K) :
    (smallSubst zero Tset σ).dom = σ.dom := by
  simp [smallSubst]

theorem smallSubst_toFun_of_mem {zero : N} {Tset : Finset (Term V N K)} {σ : Subst V N K}
    {x : V} (hx : x ∈ σ.dom) :
    (smallSubst zero Tset σ).toFun x = zap zero Tset (σ.toFun x) := by
  simp [smallSubst, Subst.ofFun_apply_of_mem hx]

theorem smallSubst_isNormalized (zero : N) (Tset : Finset (Term V N K)) (σ : Subst V N K) :
    (smallSubst zero Tset σ).IsNormalized zero := by
  intro x hx
  rw [smallSubst_dom] at hx
  rw [smallSubst_toFun_of_mem hx]
  exact isNormalized_zap zero Tset _

theorem smallSubst_isGround {zero : N} {Tset : Finset (Term V N K)} {σ : Subst V N K}
    (hg : σ.IsGround) : (smallSubst zero Tset σ).IsGround := by
  intro x hx
  rw [smallSubst_dom] at hx
  rw [smallSubst_toFun_of_mem hx]
  exact isGround_zap (hg x hx)

@[simp] theorem smallSubstLiteral_dom (zero : N) (Tset : Finset (Term V N K)) (σ : Subst V N K) :
    (smallSubstLiteral zero Tset σ).dom = σ.dom := by
  simp [smallSubstLiteral]

theorem smallSubstLiteral_toFun_of_mem {zero : N} {Tset : Finset (Term V N K)} {σ : Subst V N K}
    {x : V} (hx : x ∈ σ.dom) :
    (smallSubstLiteral zero Tset σ).toFun x = zapLiteral zero Tset (σ.toFun x) := by
  simp [smallSubstLiteral, Subst.ofFun_apply_of_mem hx]

theorem smallSubstLiteral_isNormalized (zero : N) (Tset : Finset (Term V N K)) (σ : Subst V N K) :
    (smallSubstLiteral zero Tset σ).IsNormalized zero := by
  intro x hx
  rw [smallSubstLiteral_dom] at hx
  rw [smallSubstLiteral_toFun_of_mem hx]
  exact isNormalized_zapLiteral zero Tset _

theorem smallSubstLiteral_isGround {zero : N} {Tset : Finset (Term V N K)} {σ : Subst V N K}
    (hg : σ.IsGround) : (smallSubstLiteral zero Tset σ).IsGround := by
  intro x hx
  rw [smallSubstLiteral_dom] at hx
  rw [smallSubstLiteral_toFun_of_mem hx]
  exact isGround_zapLiteral (hg x hx)

/-! ### Lemma `lem:sigmastart-zapt` (`main.tex:652–697`) -/

private theorem var_mem_dom_of_mem_constSet {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {x : V} (hx : Term.var x ∈ constSet keyToName secret prot sessions ξ) :
    x ∈ σ.dom := by
  rcases mem_constSet.mp hx with ⟨u, hu, hxu⟩
  have hxv : x ∈ u.vars := Term.vars_subset_of_mem_subterms hxu (by simp)
  rw [hrun.2.2.2.2.2.1]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hu
  rcases hu with ((hu0 | ⟨i, hui⟩) | huξ) | rfl
  · have hg : u.vars = ∅ := (hprot.1 u hu0).1
    rw [hg] at hxv; exact absurd hxv (Finset.notMem_empty x)
  · have hg : u.vars = ∅ := Session.instInit_isGround hprot (hrun.1 i) hui
    rw [hg] at hxv; exact absurd hxv (Finset.notMem_empty x)
  · exact Term.mem_varsSet.mpr ⟨u, huξ, hxv⟩
  · simp at hxv

private theorem nf_apply_mem_typedSet_of_std_nv {k : ℕ} {zero : N} {keyToName : K ↪ N}
    {secret : N} {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    {t : Term V N K} (ht : t ∈ constSet keyToName secret prot sessions ξ)
    (hstd : t.IsStandard) (hnv : ¬ t.IsVar) :
    Term.nf zero (σ.apply t) ∈ typedSet zero keyToName secret prot sessions ξ σ :=
  mem_typedSet.mpr ⟨t, mem_stdNonVarSet.mpr ⟨ht, hstd, hnv⟩, rfl⟩

mutual
  /-- Flattened list of standard factors of a term, preserving exact XOR equivalence. -/
  private def flatFactors : Term V N K → List (Term V N K)
    | .xor ts => flatFactorsList ts
    | t => [t]

  private def flatFactorsList : List (Term V N K) → List (Term V N K)
    | [] => []
    | t :: ts => flatFactors t ++ flatFactorsList ts
end

omit [LinearOrder V] [LinearOrder N] [LinearOrder K] in
private theorem mem_flatFactors_imp_mem_factors :
    ∀ n (t : Term V N K), t.treeSize ≤ n → ∀ w ∈ flatFactors t, w ∈ t.factors
  | 0, t, h => absurd (Term.treeSize_pos t) (by omega)
  | n + 1, .var _, _ => fun w hw => by
      simp only [flatFactors, List.mem_singleton] at hw; subst hw; simp
  | n + 1, .name _, _ => fun w hw => by
      simp only [flatFactors, List.mem_singleton] at hw; subst hw; simp
  | n + 1, .pk _, _ => fun w hw => by
      simp only [flatFactors, List.mem_singleton] at hw; subst hw; simp
  | n + 1, .pair _ _, _ => fun w hw => by
      simp only [flatFactors, List.mem_singleton] at hw; subst hw; simp
  | n + 1, .senc _ _, _ => fun w hw => by
      simp only [flatFactors, List.mem_singleton] at hw; subst hw; simp
  | n + 1, .aenc _ _, _ => fun w hw => by
      simp only [flatFactors, List.mem_singleton] at hw; subst hw; simp
  | n + 1, .xor ts, h => by
    have hlist : ∀ l : List (Term V N K), (∀ u ∈ l, u.treeSize ≤ n) →
        ∀ w ∈ flatFactorsList l, w ∈ Term.factorsList l := by
      intro l hl w hw
      induction l with
      | nil => simp [flatFactorsList] at hw
      | cons a as ih =>
        simp only [flatFactorsList, List.mem_append, Term.factorsList_cons,
          Multiset.mem_add] at hw ⊢
        rcases hw with h1 | h2
        · exact Or.inl (mem_flatFactors_imp_mem_factors n a (hl a List.mem_cons_self) w h1)
        · exact Or.inr (ih (fun u hu => hl u (List.mem_cons_of_mem a hu)) h2)
    intro w hw
    rw [Term.factors_xor]
    exact hlist ts (fun u hu => by have := Term.treeSize_lt_xor hu; omega) w hw

private theorem nf_xor_flatFactors (zero : N) :
    ∀ n (t : Term V N K), t.treeSize ≤ n →
      Term.nf zero (.xor (flatFactors t)) = Term.nf zero t
  | 0, t, h => absurd (Term.treeSize_pos t) (by omega)
  | n + 1, .var x, _ => by simp [flatFactors, Term.nf_xor_singleton]
  | n + 1, .name a, _ => by simp [flatFactors, Term.nf_xor_singleton]
  | n + 1, .pk k, _ => by simp [flatFactors, Term.nf_xor_singleton]
  | n + 1, .pair u v, _ => by simp [flatFactors, Term.nf_xor_singleton]
  | n + 1, .senc u v, _ => by simp [flatFactors, Term.nf_xor_singleton]
  | n + 1, .aenc u k, _ => by simp [flatFactors, Term.nf_xor_singleton]
  | n + 1, .xor ts, h => by
    rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
    have hlist : ∀ l : List (Term V N K), (∀ u ∈ l, u.treeSize ≤ n) →
        Term.nfXorSet zero (flatFactorsList l) = Term.nfXorSet zero l := by
      intro l hl
      induction l with
      | nil => simp [flatFactorsList]
      | cons a as ih =>
        simp only [flatFactorsList, Term.nfXorSet_cons]
        have happ := congrArg (Term.stdFactors zero)
          (Term.nf_xor_append (zero := zero) (flatFactors a) (flatFactorsList as))
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor, Term.nfXorSet_cons,
          Term.nfXorSet_cons, Term.nfXorSet_nil, Term.nf_nf, Term.nf_nf,
          Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at happ
        have hbot : symmDiff (Term.nfXorSet zero (flatFactorsList as)) ∅ =
            Term.nfXorSet zero (flatFactorsList as) := symmDiff_bot _
        rw [hbot] at happ
        rw [happ, ih (fun u hu => hl u (List.mem_cons_of_mem a hu))]
        congr 1
        have ha := congrArg (Term.stdFactors zero)
          (nf_xor_flatFactors zero n a (hl a List.mem_cons_self))
        rw [Term.stdFactors_nf_xor] at ha
        exact ha
    exact hlist ts (fun u hu => by have := Term.treeSize_lt_xor hu; omega)

/-- **Lemma `lem:sigmastart-zapt`** (`main.tex:652–697`), for repaired `zap` / `smallSubst`:
for every `t ∈ constSet`, `nf(t σ*) = zap(nf(t σ))`. -/
theorem lem_sigmastart_zapt {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {t : Term V N K} (ht : t ∈ constSet keyToName secret prot sessions ξ) :
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    Term.nf zero ((smallSubst zero Tset σ).apply t) =
      zap zero Tset (Term.nf zero (σ.apply t)) := by
  intro Tset
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      t ∈ constSet keyToName secret prot sessions ξ →
      Term.nf zero ((smallSubst zero Tset σ).apply t) =
        zap zero Tset (Term.nf zero (σ.apply t)) from
    h t.treeSize t le_rfl ht
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz htC
    cases t with
    | var x =>
      have hx : x ∈ σ.dom := var_mem_dom_of_mem_constSet hprot hrun htC
      rw [Subst.apply_var, Subst.apply_var, smallSubst_toFun_of_mem hx,
        (isNormalized_zap zero Tset _).nf_eq, (hrun.2.2.2.1 x hx).nf_eq]
    | name a =>
      have hmem : Term.name a ∈ Tset := by
        simpa using nf_apply_mem_typedSet_of_std_nv (zero := zero) (σ := σ) htC
          trivial (by simp)
      simp [zap_name, hmem]
    | pk key =>
      have hmem : Term.pk key ∈ Tset := by
        simpa using nf_apply_mem_typedSet_of_std_nv (zero := zero) (σ := σ) htC
          trivial (by simp)
      simp [zap_pk, hmem]
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      have huC : u ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hvC : v ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hmem : Term.nf zero (σ.apply (.pair u v)) ∈ Tset :=
        nf_apply_mem_typedSet_of_std_nv htC trivial (by simp)
      rw [Subst.apply_pair, Term.nf_pair, Subst.apply_pair, Term.nf_pair, zap_pair]
      have hmem' : Term.nf zero (.pair (Term.nf zero (σ.apply u)) (Term.nf zero (σ.apply v))) ∈
          Tset := by
        simpa [Subst.apply_pair, Term.nf_pair] using hmem
      simp only [hmem', ↓reduceIte, ih u (by omega) huC, ih v (by omega) hvC]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      have huC : u ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hvC : v ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hmem : Term.nf zero (σ.apply (.senc u v)) ∈ Tset :=
        nf_apply_mem_typedSet_of_std_nv htC trivial (by simp)
      rw [Subst.apply_senc, Term.nf_senc, Subst.apply_senc, Term.nf_senc, zap_senc]
      have hmem' : Term.nf zero (.senc (Term.nf zero (σ.apply u)) (Term.nf zero (σ.apply v))) ∈
          Tset := by
        simpa [Subst.apply_senc, Term.nf_senc] using hmem
      simp only [hmem', ↓reduceIte, ih u (by omega) huC, ih v (by omega) hvC]
    | aenc u key =>
      simp only [Term.treeSize_aenc] at hsz
      have huC : u ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by simp [Term.subterms_aenc, Term.self_mem_subterms])
      have hmem : Term.nf zero (σ.apply (.aenc u key)) ∈ Tset :=
        nf_apply_mem_typedSet_of_std_nv htC trivial (by simp)
      rw [Subst.apply_aenc, Term.nf_aenc, Subst.apply_aenc, Term.nf_aenc, zap_aenc]
      have hmem' : Term.nf zero (.aenc (Term.nf zero (σ.apply u)) key) ∈ Tset := by
        simpa [Subst.apply_aenc, Term.nf_aenc] using hmem
      simp only [hmem', ↓reduceIte, ih u (by omega) huC]
    | xor ts =>
      let facs := flatFactors (.xor ts)
      have hfacs_nf : Term.nf zero (.xor facs) = Term.nf zero (.xor ts) :=
        nf_xor_flatFactors zero (Term.xor ts).treeSize (Term.xor ts) le_rfl
      have hfacs_eq : ∀ w ∈ facs,
          Term.nf zero ((smallSubst zero Tset σ).apply w) =
            zap zero Tset (Term.nf zero (σ.apply w)) := by
        intro w hw
        have hwf : w ∈ (Term.xor ts).factors :=
          mem_flatFactors_imp_mem_factors (Term.xor ts).treeSize (Term.xor ts) le_rfl w hw
        have hlt : w.treeSize < (Term.xor ts).treeSize := Term.treeSize_lt_xor_of_mem_factors hwf
        have hwC : w ∈ constSet keyToName secret prot sessions ξ :=
          mem_constSet_trans htC (Term.factor_mem_subterms hwf)
        exact ih w (by omega) hwC
      calc
        Term.nf zero ((smallSubst zero Tset σ).apply (.xor ts))
            = Term.nf zero ((smallSubst zero Tset σ).apply (Term.nf zero (.xor ts))) :=
                (Subst.nf_apply_nf zero _ _).symm
        _ = Term.nf zero ((smallSubst zero Tset σ).apply (Term.nf zero (.xor facs))) := by
              rw [hfacs_nf]
        _ = Term.nf zero (.xor (facs.map (fun w =>
              Term.nf zero ((smallSubst zero Tset σ).apply w)))) :=
              Subst.nf_apply_nf_xor zero _ facs
        _ = Term.nf zero (.xor (facs.map (fun w =>
              zap zero Tset (Term.nf zero (σ.apply w))))) := by
              congr 2; exact List.map_congr_left hfacs_eq
        _ = Term.nf zero (.xor ((facs.map (fun w => Term.nf zero (σ.apply w))).map
              (zap zero Tset))) := by
              rw [List.map_map]; rfl
        _ = zap zero Tset (Term.nf zero (.xor (facs.map (fun w => Term.nf zero (σ.apply w))))) :=
              (zap_nf_xor_of_normalized zero Tset _ (fun u hu => by
                rcases List.mem_map.mp hu with ⟨w, _, rfl⟩
                exact Term.isNormalized_nf zero _)).symm
        _ = zap zero Tset (Term.nf zero (σ.apply (Term.nf zero (.xor facs)))) := by
              rw [Subst.nf_apply_nf_xor]
        _ = zap zero Tset (Term.nf zero (σ.apply (Term.nf zero (.xor ts)))) := by
              rw [hfacs_nf]
        _ = zap zero Tset (Term.nf zero (σ.apply (.xor ts))) := by
              rw [Subst.nf_apply_nf]

/-- **Lemma `lem:sigmastart-zapt`** (`main.tex:652–697`), for literal `zapLiteral`. -/
theorem lem_sigmastart_zapt_literal {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {t : Term V N K} (ht : t ∈ constSet keyToName secret prot sessions ξ) :
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    Term.nf zero ((smallSubstLiteral zero Tset σ).apply t) =
      zapLiteral zero Tset (Term.nf zero (σ.apply t)) := by
  intro Tset
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      t ∈ constSet keyToName secret prot sessions ξ →
      Term.nf zero ((smallSubstLiteral zero Tset σ).apply t) =
        zapLiteral zero Tset (Term.nf zero (σ.apply t)) from
    h t.treeSize t le_rfl ht
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz htC
    cases t with
    | var x =>
      have hx : x ∈ σ.dom := var_mem_dom_of_mem_constSet hprot hrun htC
      rw [Subst.apply_var, Subst.apply_var, smallSubstLiteral_toFun_of_mem hx,
        (isNormalized_zapLiteral zero Tset _).nf_eq, (hrun.2.2.2.1 x hx).nf_eq]
    | name _ => simp
    | pk key =>
      have hmem : Term.pk key ∈ Tset := by
        simpa using nf_apply_mem_typedSet_of_std_nv (zero := zero) (σ := σ) htC
          trivial (by simp)
      simp [zapLiteral_pk, hmem]
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      have huC : u ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hvC : v ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hmem : Term.nf zero (σ.apply (.pair u v)) ∈ Tset :=
        nf_apply_mem_typedSet_of_std_nv htC trivial (by simp)
      rw [Subst.apply_pair, Term.nf_pair, Subst.apply_pair, Term.nf_pair, zapLiteral_pair]
      have hmem' : Term.nf zero (.pair (Term.nf zero (σ.apply u)) (Term.nf zero (σ.apply v))) ∈
          Tset := by
        simpa [Subst.apply_pair, Term.nf_pair] using hmem
      simp only [hmem', ↓reduceIte, ih u (by omega) huC, ih v (by omega) hvC]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      have huC : u ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hvC : v ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hmem : Term.nf zero (σ.apply (.senc u v)) ∈ Tset :=
        nf_apply_mem_typedSet_of_std_nv htC trivial (by simp)
      rw [Subst.apply_senc, Term.nf_senc, Subst.apply_senc, Term.nf_senc, zapLiteral_senc]
      have hmem' : Term.nf zero (.senc (Term.nf zero (σ.apply u)) (Term.nf zero (σ.apply v))) ∈
          Tset := by
        simpa [Subst.apply_senc, Term.nf_senc] using hmem
      simp only [hmem', ↓reduceIte, ih u (by omega) huC, ih v (by omega) hvC]
    | aenc u key =>
      simp only [Term.treeSize_aenc] at hsz
      have huC : u ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans htC (by simp [Term.subterms_aenc, Term.self_mem_subterms])
      have hmem : Term.nf zero (σ.apply (.aenc u key)) ∈ Tset :=
        nf_apply_mem_typedSet_of_std_nv htC trivial (by simp)
      rw [Subst.apply_aenc, Term.nf_aenc, Subst.apply_aenc, Term.nf_aenc, zapLiteral_aenc]
      have hmem' : Term.nf zero (.aenc (Term.nf zero (σ.apply u)) key) ∈ Tset := by
        simpa [Subst.apply_aenc, Term.nf_aenc] using hmem
      simp only [hmem', ↓reduceIte, ih u (by omega) huC]
    | xor ts =>
      let facs := flatFactors (.xor ts)
      have hfacs_nf : Term.nf zero (.xor facs) = Term.nf zero (.xor ts) :=
        nf_xor_flatFactors zero (Term.xor ts).treeSize (Term.xor ts) le_rfl
      have hfacs_eq : ∀ w ∈ facs,
          Term.nf zero ((smallSubstLiteral zero Tset σ).apply w) =
            zapLiteral zero Tset (Term.nf zero (σ.apply w)) := by
        intro w hw
        have hwf : w ∈ (Term.xor ts).factors :=
          mem_flatFactors_imp_mem_factors (Term.xor ts).treeSize (Term.xor ts) le_rfl w hw
        have hlt : w.treeSize < (Term.xor ts).treeSize := Term.treeSize_lt_xor_of_mem_factors hwf
        have hwC : w ∈ constSet keyToName secret prot sessions ξ :=
          mem_constSet_trans htC (Term.factor_mem_subterms hwf)
        exact ih w (by omega) hwC
      calc
        Term.nf zero ((smallSubstLiteral zero Tset σ).apply (.xor ts))
            = Term.nf zero ((smallSubstLiteral zero Tset σ).apply (Term.nf zero (.xor ts))) :=
                (Subst.nf_apply_nf zero _ _).symm
        _ = Term.nf zero ((smallSubstLiteral zero Tset σ).apply (Term.nf zero (.xor facs))) := by
              rw [hfacs_nf]
        _ = Term.nf zero (.xor (facs.map (fun w =>
              Term.nf zero ((smallSubstLiteral zero Tset σ).apply w)))) :=
              Subst.nf_apply_nf_xor zero _ facs
        _ = Term.nf zero (.xor (facs.map (fun w =>
              zapLiteral zero Tset (Term.nf zero (σ.apply w))))) := by
              congr 2; exact List.map_congr_left hfacs_eq
        _ = Term.nf zero (.xor ((facs.map (fun w => Term.nf zero (σ.apply w))).map
              (zapLiteral zero Tset))) := by
              rw [List.map_map]; rfl
        _ = zapLiteral zero Tset (Term.nf zero (.xor (facs.map (fun w =>
              Term.nf zero (σ.apply w))))) :=
              (zapLiteral_nf_xor_of_normalized zero Tset _ (fun u hu => by
                rcases List.mem_map.mp hu with ⟨w, _, rfl⟩
                exact Term.isNormalized_nf zero _)).symm
        _ = zapLiteral zero Tset (Term.nf zero (σ.apply (Term.nf zero (.xor facs)))) := by
              rw [Subst.nf_apply_nf_xor]
        _ = zapLiteral zero Tset (Term.nf zero (σ.apply (Term.nf zero (.xor ts)))) := by
              rw [hfacs_nf]
        _ = zapLiteral zero Tset (Term.nf zero (σ.apply (.xor ts))) := by
              rw [Subst.nf_apply_nf]

/-! ### Theorem `thm:simulate` (`main.tex:699–724`) -/

/-- Structural inversion for terms in `typedSet`: every `.pk k ∈ typedSet` implies
`.name (keyToName k) ∈ typedSet`, and every `.aenc u k ∈ typedSet` implies both
`.pk k ∈ typedSet` and `.name (keyToName k) ∈ typedSet`. -/
private theorem typedSet_key_closure {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K} :
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    (∀ key : K, Term.pk key ∈ Tset → Term.name (keyToName key) ∈ Tset) ∧
    (∀ (u : Term V N K) (key : K), Term.aenc u key ∈ Tset →
      Term.pk key ∈ Tset ∧ Term.name (keyToName key) ∈ Tset) := by
  intro Tset
  constructor
  · intro key hpk
    rcases mem_typedSet.mp hpk with ⟨s, hsD, hseq⟩
    rcases mem_stdNonVarSet.mp hsD with ⟨hsC, hsstd, hsnv⟩
    cases s with
    | var _ => exact absurd trivial hsnv
    | xor _ => exact absurd hsstd (by simp)
    | name _ | pair _ _ | senc _ _ | aenc _ _ => simp at hseq
    | pk key' =>
      simp only [Subst.apply_pk, Term.nf_pk, Term.pk.injEq] at hseq
      subst hseq
      have hkC : Term.name (keyToName key') ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans hsC (by simp [Term.subterms_pk])
      exact mem_typedSet.mpr ⟨.name (keyToName key'),
        mem_stdNonVarSet.mpr ⟨hkC, trivial, by simp⟩, by simp⟩
  · intro u key haenc
    rcases mem_typedSet.mp haenc with ⟨s, hsD, hseq⟩
    rcases mem_stdNonVarSet.mp hsD with ⟨hsC, hsstd, hsnv⟩
    cases s with
    | var _ => exact absurd trivial hsnv
    | xor _ => exact absurd hsstd (by simp)
    | name _ | pk _ | pair _ _ | senc _ _ => simp at hseq
    | aenc u₀ key' =>
      simp only [Subst.apply_aenc, Term.nf_aenc, Term.aenc.injEq] at hseq
      rcases hseq with ⟨_, rfl⟩
      have hpkC : Term.pk key' ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans hsC (by simp [Term.subterms_aenc])
      have hkC : Term.name (keyToName key') ∈ constSet keyToName secret prot sessions ξ :=
        mem_constSet_trans hsC (by simp [Term.subterms_aenc])
      exact ⟨mem_typedSet.mpr ⟨.pk key',
          mem_stdNonVarSet.mpr ⟨hpkC, trivial, by simp⟩, by simp⟩,
        mem_typedSet.mpr ⟨.name (keyToName key'),
          mem_stdNonVarSet.mpr ⟨hkC, trivial, by simp⟩, by simp⟩⟩

mutual
  /-- Simulating any typed normal derivation under `zap` (`main.tex:705–723`), without requiring
  `0 ∈ X` (since `0` is derivable from any set by nullary `xor`). -/
  private theorem zap_derives_of_typed_normal {zero : N} {keyToName : K ↪ N}
      {Tset : Finset (Term V N K)}
      (hpk : ∀ key : K, Term.pk key ∈ Tset → Term.name (keyToName key) ∈ Tset)
      (haenc : ∀ (u : Term V N K) (key : K), Term.aenc u key ∈ Tset →
        Term.pk key ∈ Tset ∧ Term.name (keyToName key) ∈ Tset) :
      {t : Term V N K} → (π : Derivation zero keyToName t) →
        π.IsNormal → IsTypedDeriv Tset π →
        Derivation.Derives zero keyToName (π.axioms.image (zap zero Tset)) (zap zero Tset t)
    | t, .ax _, _, _ =>
      Derivation.derives_of_mem
        (by
          rw [Derivation.axioms_ax]
          exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self t))
        (isNormalized_zap zero Tset t)
    | u, .splitL (t₂ := v) π₁, hnorm, hty => by
      have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.splitL hδ)
      have h1mem : Term.pair u v ∈ Tset := by
        rcases h1ty π₁ (.refl π₁) with hc | ht | hns
        · exact absurd hc hnorm.1
        · exact ht.2.2
        · exact absurd trivial hns
      have h1norm : Term.IsNormalized zero (.pair u v) := Derivation.isNormalized_conc π₁
      have hzap_eq : zap zero Tset (.pair u v) = .pair (zap zero Tset u) (zap zero Tset v) := by
        rw [zap_pair, h1norm.nf_eq]; simp [h1mem]
      rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.2 h1ty with ⟨δ₁, hδ₁⟩
      rw [Derivation.axioms_splitL]
      exact ⟨.splitL (Derivation.castConc hzap_eq δ₁), by simpa using hδ₁⟩
    | v, .splitR (t₁ := u) π₁, hnorm, hty => by
      have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.splitR hδ)
      have h1mem : Term.pair u v ∈ Tset := by
        rcases h1ty π₁ (.refl π₁) with hc | ht | hns
        · exact absurd hc hnorm.1
        · exact ht.2.2
        · exact absurd trivial hns
      have h1norm : Term.IsNormalized zero (.pair u v) := Derivation.isNormalized_conc π₁
      have hzap_eq : zap zero Tset (.pair u v) = .pair (zap zero Tset u) (zap zero Tset v) := by
        rw [zap_pair, h1norm.nf_eq]; simp [h1mem]
      rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.2 h1ty with ⟨δ₁, hδ₁⟩
      rw [Derivation.axioms_splitR]
      exact ⟨.splitR (Derivation.castConc hzap_eq δ₁), by simpa using hδ₁⟩
    | u, .sdec (v := v) π₁ π₂, hnorm, hty => by
      have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.sdec₁ π₂ hδ)
      have h2ty : IsTypedDeriv Tset π₂ := fun δ hδ => hty δ (.sdec₂ π₁ hδ)
      have h1mem : Term.senc u v ∈ Tset := by
        rcases h1ty π₁ (.refl π₁) with hc | ht | hns
        · exact absurd hc hnorm.1
        · exact ht.2.2
        · exact absurd trivial hns
      have h1norm : Term.IsNormalized zero (.senc u v) := Derivation.isNormalized_conc π₁
      have hzap_eq : zap zero Tset (.senc u v) = .senc (zap zero Tset u) (zap zero Tset v) := by
        rw [zap_senc, h1norm.nf_eq]; simp [h1mem]
      rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.2.1 h1ty with ⟨δ₁, hδ₁⟩
      rcases zap_derives_of_typed_normal hpk haenc π₂ hnorm.2.2 h2ty with ⟨δ₂, hδ₂⟩
      rw [Derivation.axioms_sdec, Finset.image_union]
      exact ⟨.sdec (Derivation.castConc hzap_eq δ₁) δ₂, by
        rw [Derivation.axioms_sdec, Derivation.axioms_castConc]
        exact Finset.union_subset_union hδ₁ hδ₂⟩
    | u, .adec (k := key) π₁ π₂, hnorm, hty => by
      have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.adec₁ π₂ hδ)
      have h2ty : IsTypedDeriv Tset π₂ := fun δ hδ => hty δ (.adec₂ π₁ hδ)
      have h1mem : Term.aenc u key ∈ Tset := by
        rcases h1ty π₁ (.refl π₁) with hc | ht | hns
        · exact absurd hc hnorm.1
        · exact ht.2.2
        · exact absurd trivial hns
      have h1norm : Term.IsNormalized zero (.aenc u key) := Derivation.isNormalized_conc π₁
      have hzap1 : zap zero Tset (.aenc u key) = .aenc (zap zero Tset u) key := by
        rw [zap_aenc, h1norm.nf_eq]; simp [h1mem]
      have hzap2 : zap zero Tset (.name (keyToName key)) = .name (keyToName key) := by
        rw [zap_name]; simp [(haenc u key h1mem).2]
      rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.2.1 h1ty with ⟨δ₁, hδ₁⟩
      rcases zap_derives_of_typed_normal hpk haenc π₂ hnorm.2.2 h2ty with ⟨δ₂, hδ₂⟩
      rw [Derivation.axioms_adec, Finset.image_union]
      exact ⟨.adec (Derivation.castConc hzap1 δ₁) (Derivation.castConc hzap2 δ₂), by
        rw [Derivation.axioms_adec, Derivation.axioms_castConc, Derivation.axioms_castConc]
        exact Finset.union_subset_union hδ₁ hδ₂⟩
    | .pk key, .pk π₁, hnorm, hty => by
      rw [zap_pk]
      split_ifs with hmem
      · have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.pk hδ)
        have hzap1 : zap zero Tset (.name (keyToName key)) = .name (keyToName key) := by
          rw [zap_name]; simp [hpk key hmem]
        rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm h1ty with ⟨δ₁, hδ₁⟩
        rw [Derivation.axioms_pk]
        exact ⟨.pk (Derivation.castConc hzap1 δ₁), by simpa using hδ₁⟩
      · exact Derivation.derives_zero _
    | .pair u v, .pair π₁ π₂, hnorm, hty => by
      rw [zap_pair]
      split_ifs with hmem
      · have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.pair₁ π₂ hδ)
        have h2ty : IsTypedDeriv Tset π₂ := fun δ hδ => hty δ (.pair₂ π₁ hδ)
        rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.1 h1ty with ⟨δ₁, hδ₁⟩
        rcases zap_derives_of_typed_normal hpk haenc π₂ hnorm.2 h2ty with ⟨δ₂, hδ₂⟩
        rw [Derivation.axioms_pair, Finset.image_union]
        exact ⟨.pair δ₁ δ₂, by
          rw [Derivation.axioms_pair]; exact Finset.union_subset_union hδ₁ hδ₂⟩
      · exact Derivation.derives_zero _
    | .senc u v, .senc π₁ π₂, hnorm, hty => by
      rw [zap_senc]
      split_ifs with hmem
      · have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.senc₁ π₂ hδ)
        have h2ty : IsTypedDeriv Tset π₂ := fun δ hδ => hty δ (.senc₂ π₁ hδ)
        rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.1 h1ty with ⟨δ₁, hδ₁⟩
        rcases zap_derives_of_typed_normal hpk haenc π₂ hnorm.2 h2ty with ⟨δ₂, hδ₂⟩
        rw [Derivation.axioms_senc, Finset.image_union]
        exact ⟨.senc δ₁ δ₂, by
          rw [Derivation.axioms_senc]; exact Finset.union_subset_union hδ₁ hδ₂⟩
      · exact Derivation.derives_zero _
    | .aenc u key, .aenc π₁ π₂, hnorm, hty => by
      rw [zap_aenc]
      split_ifs with hmem
      · have h1ty : IsTypedDeriv Tset π₁ := fun δ hδ => hty δ (.aenc₁ π₂ hδ)
        have h2ty : IsTypedDeriv Tset π₂ := fun δ hδ => hty δ (.aenc₂ π₁ hδ)
        have hnorm_aenc : Term.IsNormalized zero (.aenc u key) :=
          Derivation.isNormalized_conc (.aenc π₁ π₂)
        rw [hnorm_aenc.nf_eq] at hmem
        have hzap2 : zap zero Tset (.pk key) = .pk key := by
          rw [zap_pk]; simp [(haenc u key hmem).1]
        rcases zap_derives_of_typed_normal hpk haenc π₁ hnorm.1 h1ty with ⟨δ₁, hδ₁⟩
        rcases zap_derives_of_typed_normal hpk haenc π₂ hnorm.2 h2ty with ⟨δ₂, hδ₂⟩
        rw [Derivation.axioms_aenc, Finset.image_union]
        exact ⟨.aenc δ₁ (Derivation.castConc hzap2 δ₂), by
          rw [Derivation.axioms_aenc, Derivation.axioms_castConc]
          exact Finset.union_subset_union hδ₁ hδ₂⟩
      · exact Derivation.derives_zero _
    | t, .xor (ts := ts) ps ht, hnorm, hty => by
      have hps_ty : ∀ {s} (δ : Derivation zero keyToName s), Derivation.IsSubproofList δ ps →
          δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard :=
        fun δ hδ => hty δ (.xor hδ)
      rcases zap_derives_of_typed_normal_list hpk haenc ps hnorm.2.2.2.2.2 hps_ty with ⟨qs, hqs⟩
      have hts_norm : ∀ u ∈ ts, Term.IsNormalized zero u := fun u hu =>
        Derivation.isNormalized_conc (Derivation.getByMem ps hu)
      have hzap_eq : zap zero Tset t = Term.nf zero (.xor (ts.map (zap zero Tset))) := by
        rw [ht]
        exact zap_nf_xor_of_normalized zero Tset ts hts_norm
      rw [Derivation.axioms_xor]
      exact ⟨.xor qs hzap_eq, by rw [Derivation.axioms_xor]; exact hqs⟩

  private theorem zap_derives_of_typed_normal_list {zero : N} {keyToName : K ↪ N}
      {Tset : Finset (Term V N K)}
      (hpk : ∀ key : K, Term.pk key ∈ Tset → Term.name (keyToName key) ∈ Tset)
      (haenc : ∀ (u : Term V N K) (key : K), Term.aenc u key ∈ Tset →
        Term.pk key ∈ Tset ∧ Term.name (keyToName key) ∈ Tset) :
      {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
        Derivation.IsNormalList ps →
        (∀ {s} (δ : Derivation zero keyToName s), Derivation.IsSubproofList δ ps →
          δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard) →
        ∃ qs : DerivList zero keyToName (ts.map (zap zero Tset)),
          Derivation.axiomsList qs ⊆ (Derivation.axiomsList ps).image (zap zero Tset)
    | _, .nil, _, _ => ⟨.nil, by simp⟩
    | _, .cons π ps, hns, hty => by
      have hπn := ((Derivation.isNormalList_cons_iff π ps).mp hns).1
      have hpsn := ((Derivation.isNormalList_cons_iff π ps).mp hns).2
      have hπty : IsTypedDeriv Tset π := fun δ hδ => hty δ (.head ps hδ)
      have hpsty : ∀ {s} (δ : Derivation zero keyToName s), Derivation.IsSubproofList δ ps →
          δ.IsConstructor ∨ IsTyped zero Tset s ∨ ¬ s.IsStandard :=
        fun δ hδ => hty δ (.tail π hδ)
      rcases zap_derives_of_typed_normal hpk haenc π hπn hπty with ⟨δ, hδ⟩
      rcases zap_derives_of_typed_normal_list hpk haenc ps hpsn hpsty with ⟨qs, hqs⟩
      rw [Derivation.axiomsList_cons, Finset.image_union]
      exact ⟨.cons δ qs, by
        rw [Derivation.axiomsList_cons]; exact Finset.union_subset_union hδ hqs⟩
end

/-- **Theorem `thm:simulate`** (`main.tex:699–724`): for any `i ≤ ξ.length` and `t ∈ constSet`,
if `nf(Xᵢσ) ⊢_dy nf(tσ)`, then `nf(Xᵢσ*) ⊢_dy nf(tσ*)`. -/
theorem thm_simulate {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {i : ℕ} (hi : i ≤ ξ.length) {t : Term V N K}
    (ht : t ∈ constSet keyToName secret prot sessions ξ)
    (hder : Derivation.Derives zero keyToName
      (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i)) (Term.nf zero (σ.apply t))) :
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    Derivation.Derives zero keyToName
      ((smallSubst zero Tset σ).nfApplySet zero (knowledgeAt prot.initKnowledge ξ i))
      (Term.nf zero ((smallSubst zero Tset σ).apply t)) := by
  intro Tset
  rcases thm_rustur (secret := secret) hprot hrun hi hder with ⟨π, hπn, hπty, hπax⟩
  have hcl := typedSet_key_closure (zero := zero) (keyToName := keyToName) (secret := secret)
    (prot := prot) (sessions := sessions) (ξ := ξ) (σ := σ)
  rcases zap_derives_of_typed_normal hcl.1 hcl.2 π hπn hπty with ⟨δ, hδ⟩
  rw [lem_sigmastart_zapt hprot hrun ht]
  refine ⟨δ, hδ.trans ?_⟩
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  rcases Subst.mem_nfApplySet.mp (hπax hu) with ⟨a, ha, rfl⟩
  have haC : a ∈ constSet keyToName secret prot sessions ξ :=
    knowledgeAt_subset_constSet keyToName secret prot sessions ξ i ha
  exact Subst.mem_nfApplySet.mpr ⟨a, ha, lem_sigmastart_zapt hprot hrun haC⟩

/-- Attack preservation: if `(ξ, σ)` is an attack for `sessions`, then `(ξ, σ*)` is also an attack
for the same sessions `sessions` (`main.tex:699–701, 758`). -/
theorem smallSubst_isAttackOfSessions {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hatk : IsAttackOfSessions zero keyToName secret prot sessions ξ σ) :
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    IsAttackOfSessions zero keyToName secret prot sessions ξ (smallSubst zero Tset σ) := by
  intro Tset
  rcases hatk with ⟨hrun, hsec⟩
  refine ⟨⟨hrun.1, hrun.2.1, hrun.2.2.1, smallSubst_isNormalized zero Tset σ,
    smallSubst_isGround hrun.2.2.2.2.1, by simp [hrun.2.2.2.2.2.1], ?_⟩, ?_⟩
  · intro i hi
    have hrC : (ξ[i]).1 ∈ constSet keyToName secret prot sessions ξ :=
      stepTerms_subset_constSet _ _ _ _ _
        (mem_stepTerms.mpr ⟨ξ[i], List.getElem_mem hi, Or.inl rfl⟩)
    exact thm_simulate hprot hrun (le_of_lt hi) hrC (hrun.2.2.2.2.2.2 i hi)
  · have hsecC : Term.name secret ∈ constSet keyToName secret prot sessions ξ :=
      secret_mem_constSet _ _ _ _ _
    have hsec' : Derivation.Derives zero keyToName
        (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ ξ.length))
        (Term.nf zero (σ.apply (.name secret))) := by simpa using hsec
    simpa using thm_simulate hprot hrun le_rfl hsecC hsec'

/-! ### Lemma `lem:stzapnfintsub` and Theorem `thm:vintsub-small` (`main.tex:728–753`) -/

private theorem zap_isStandard_of_isStandard {zero : N} {Tset : Finset (Term V N K)}
    {w : Term V N K} (hw : w.IsStandard) : (zap zero Tset w).IsStandard := by
  cases w with
  | var _ => simp
  | name _ => rw [zap_name]; split_ifs <;> simp
  | pk _ => rw [zap_pk]; split_ifs <;> simp
  | pair _ _ => rw [zap_pair]; split_ifs <;> simp
  | senc _ _ => rw [zap_senc]; split_ifs <;> simp
  | aenc _ _ => rw [zap_aenc]; split_ifs <;> simp
  | xor _ => exact absurd hw (by simp)

private theorem mem_nfXorSet_exists_ss {zero : N} {ts : List (Term V N K)} {v : Term V N K}
    (hv : v ∈ Term.nfXorSet zero ts) :
    ∃ u ∈ ts, v ∈ Term.stdFactors zero (Term.nf zero u) := by
  induction ts with
  | nil => simp at hv
  | cons u us ih =>
    simp only [Term.nfXorSet_cons, Finset.mem_symmDiff] at hv
    rcases hv with ⟨hu, _⟩ | ⟨hus, _⟩
    · exact ⟨u, List.mem_cons_self, hu⟩
    · rcases ih hus with ⟨w, hw, hvw⟩
      exact ⟨w, List.mem_cons_of_mem u hw, hvw⟩

/-- If `v` is normalized and ground, and `zap zero Tset v = t` where `t` is standard and `≠ 0`,
then there is a standard normalized ground term `w ∈ Tset` such that `zap zero Tset w = t`. -/
private theorem exists_typed_preimage_of_zap_standard_ne_zero {zero : N}
    {Tset : Finset (Term V N K)} {v t : Term V N K}
    (hvnorm : Term.IsNormalized zero v) (hvg : v.IsGround)
    (htstd : t.IsStandard) (htnz : t ≠ .name zero)
    (hvt : zap zero Tset v = t) :
    ∃ w : Term V N K, w.IsStandard ∧ Term.IsNormalized zero w ∧ w ∈ Tset ∧
      zap zero Tset w = t := by
  have hstd_case : ∀ {w : Term V N K}, w.IsStandard → Term.IsNormalized zero w →
      w.IsGround → zap zero Tset w = t → w ∈ Tset := by
    intro w hwstd hwnorm hwg hwz
    cases w with
    | var _ => simp at hwg
    | name a =>
      rw [zap_name] at hwz; split_ifs at hwz with hm
      · exact hm
      · exact absurd hwz.symm htnz
    | pk key =>
      rw [zap_pk] at hwz; split_ifs at hwz with hm
      · exact hm
      · exact absurd hwz.symm htnz
    | pair a b =>
      rw [zap_pair, hwnorm.nf_eq] at hwz; split_ifs at hwz with hm
      · exact hm
      · exact absurd hwz.symm htnz
    | senc a b =>
      rw [zap_senc, hwnorm.nf_eq] at hwz; split_ifs at hwz with hm
      · exact hm
      · exact absurd hwz.symm htnz
    | aenc a key =>
      rw [zap_aenc, hwnorm.nf_eq] at hwz; split_ifs at hwz with hm
      · exact hm
      · exact absurd hwz.symm htnz
    | xor _ => exact absurd hwstd (by simp)
  cases v with
  | var _ => simp at hvg
  | name a => exact ⟨.name a, trivial, hvnorm, hstd_case trivial hvnorm hvg hvt, hvt⟩
  | pk key => exact ⟨.pk key, trivial, hvnorm, hstd_case trivial hvnorm hvg hvt, hvt⟩
  | pair a b => exact ⟨.pair a b, trivial, hvnorm, hstd_case trivial hvnorm hvg hvt, hvt⟩
  | senc a b => exact ⟨.senc a b, trivial, hvnorm, hstd_case trivial hvnorm hvg hvt, hvt⟩
  | aenc a key => exact ⟨.aenc a key, trivial, hvnorm, hstd_case trivial hvnorm hvg hvt, hvt⟩
  | xor ts =>
    have hspec := Term.isNormalized_xor_spec hvnorm
    rw [zap_xor] at hvt
    have htmem : t ∈ Term.nfXorSet zero (ts.map (zap zero Tset)) := by
      have hsf := congrArg (Term.stdFactors zero) hvt
      rw [Term.stdFactors_nf_xor, Term.stdFactors_of_standard_ne_zero htstd htnz] at hsf
      rw [hsf]; exact Finset.mem_singleton_self t
    rcases mem_nfXorSet_exists_ss htmem with ⟨u, hu, htu⟩
    rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
    have hwsp := hspec.2.2.1 w hw
    have hwz_norm : Term.IsNormalized zero (zap zero Tset w) := isNormalized_zap zero Tset w
    have hwz_std : (zap zero Tset w).IsStandard := zap_isStandard_of_isStandard hwsp.1
    rw [hwz_norm.nf_eq] at htu
    have hwz_nz : zap zero Tset w ≠ .name zero := fun h => by
      rw [h, Term.stdFactors_name_zero] at htu; exact Finset.notMem_empty t htu
    rw [Term.stdFactors_of_standard_ne_zero hwz_std hwz_nz, Finset.mem_singleton] at htu
    have hwg : w.IsGround := by
      have hwf : w ∈ (Term.xor ts).factors := by
        have hnz : Term.xor ts ≠ .name zero := by simp
        rw [Term.mem_factors_iff_mem_stdFactors hvnorm hnz, hspec.2.2.2]
        exact List.mem_toFinset.mpr hw
      simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hvg ⊢
      intro x hx; exact hvg x (Term.vars_subset_of_mem_factors hwf hx)
    exact ⟨w, hwsp.1, hwsp.2.2, hstd_case hwsp.1 hwsp.2.2 hwg htu.symm, htu.symm⟩

private theorem nf_apply_isGround_of_mem_constSet {k : ℕ} {zero : N} {keyToName : K ↪ N}
    {secret : N} {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {t : Term V N K} (ht : t ∈ constSet keyToName secret prot sessions ξ) :
    (Term.nf zero (σ.apply t)).IsGround := by
  have hdom : t.vars ⊆ σ.dom := by
    intro x hx
    exact var_mem_dom_of_mem_constSet hprot hrun
      (mem_constSet_trans ht (Term.var_mem_subterms_of_mem_vars hx))
  have hg := Subst.isGround_apply hrun.2.2.2.2.1 hdom
  simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hg ⊢
  intro x hx; exact hg x (Term.vars_nf_subset zero _ hx)

/-- **Lemma `lem:stzapnfintsub`** (`main.tex:728–743`), proved unconditionally for repaired `zap`:
for every `u ∈ zap(nf(T_p σ))`, `st(u) ⊆ zap(nf(T_p σ))`. -/
theorem lem_stzapnfintsub {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ) :
    let T_p := constSet keyToName secret prot sessions ξ
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    let Z := (σ.nfApplySet zero T_p).image (zap zero Tset)
    ∀ u ∈ Z, Term.subterms keyToName u ⊆ Z := by
  intro T_p Tset Z
  suffices h : ∀ n (u : Term V N K), u.treeSize ≤ n → u ∈ Z → Term.subterms keyToName u ⊆ Z from
    fun u hu => h u.treeSize u le_rfl hu
  intro n
  induction n with
  | zero => intro u hsz; exact absurd (Term.treeSize_pos u) (by omega)
  | succ n ih =>
    intro u hsz huZ
    rcases Finset.mem_image.mp huZ with ⟨v, hv, hvu⟩
    rcases Subst.mem_nfApplySet.mp hv with ⟨t, htC, rfl⟩
    have hvnorm : Term.IsNormalized zero (Term.nf zero (σ.apply t)) := Term.isNormalized_nf zero _
    have hvg : (Term.nf zero (σ.apply t)).IsGround :=
      nf_apply_isGround_of_mem_constSet hprot hrun htC
    cases u with
    | var _ => simpa using Finset.singleton_subset_iff.mpr huZ
    | name _ => simpa using Finset.singleton_subset_iff.mpr huZ
    | pk key =>
      rcases exists_typed_preimage_of_zap_standard_ne_zero (t := .pk key) hvnorm hvg trivial
        (by simp) hvu with ⟨w, hwstd, hwnorm, hwT, hwz⟩
      have hweq : w = .pk key := by
        cases w with
        | var _ => simp at hwz
        | name _ => rw [zap_name] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pk key' =>
          rw [zap_pk] at hwz; simp only [hwT, ↓reduceIte] at hwz; exact hwz
        | pair _ _ =>
          rw [zap_pair, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | senc _ _ =>
          rw [zap_senc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | aenc _ _ =>
          rw [zap_aenc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | xor _ => exact absurd hwstd (by simp)
      subst hweq
      have hkT : Term.name (keyToName key) ∈ Tset :=
        (typedSet_key_closure (zero := zero) (keyToName := keyToName) (secret := secret)
          (prot := prot) (sessions := sessions) (ξ := ξ) (σ := σ)).1 key hwT
      rcases mem_typedSet.mp hwT with ⟨p, hpD, hpeq⟩
      have hpC : p ∈ T_p := (mem_stdNonVarSet.mp hpD).1
      have hp_eq : p = .pk key := by
        rcases mem_stdNonVarSet.mp hpD with ⟨_, hpstd, hpnv⟩
        cases p with
        | var _ => exact absurd trivial hpnv
        | xor _ => exact absurd hpstd (by simp)
        | name _ | pair _ _ | senc _ _ | aenc _ _ => simp at hpeq
        | pk key' => simpa using hpeq
      subst hp_eq
      have hkC : Term.name (keyToName key) ∈ T_p :=
        mem_constSet_trans hpC (by simp [Term.subterms_pk])
      have hkZ : Term.name (keyToName key) ∈ Z := by
        refine Finset.mem_image.mpr ⟨.name (keyToName key),
          Subst.mem_nfApplySet.mpr ⟨.name (keyToName key), hkC, by simp⟩, ?_⟩
        rw [zap_name]; simp [hkT]
      rw [Term.subterms_pk]
      exact Finset.insert_subset huZ (Finset.singleton_subset_iff.mpr hkZ)
    | pair a b =>
      simp only [Term.treeSize_pair] at hsz
      rcases exists_typed_preimage_of_zap_standard_ne_zero (t := .pair a b) hvnorm hvg trivial
        (by simp) hvu with ⟨w, hwstd, hwnorm, hwT, hwz⟩
      have hpair : ∃ v₁ v₂, w = .pair v₁ v₂ ∧ zap zero Tset v₁ = a ∧ zap zero Tset v₂ = b := by
        cases w with
        | var _ => simp at hwz
        | name _ => rw [zap_name] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pk _ => rw [zap_pk] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pair v₁ v₂ =>
          rw [zap_pair, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte, Term.pair.injEq] at hwz
          exact ⟨v₁, v₂, rfl, hwz.1, hwz.2⟩
        | senc _ _ =>
          rw [zap_senc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | aenc _ _ =>
          rw [zap_aenc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | xor _ => exact absurd hwstd (by simp)
      rcases hpair with ⟨v₁, v₂, rfl, rfl, rfl⟩
      rcases mem_typedSet.mp hwT with ⟨p, hpD, hpeq⟩
      rcases mem_stdNonVarSet.mp hpD with ⟨hpC, hpstd, hpnv⟩
      have hp_pair : ∃ p₁ p₂, p = .pair p₁ p₂ ∧
          Term.nf zero (σ.apply p₁) = v₁ ∧ Term.nf zero (σ.apply p₂) = v₂ := by
        cases p with
        | var _ => exact absurd trivial hpnv
        | xor _ => exact absurd hpstd (by simp)
        | name _ | pk _ | senc _ _ | aenc _ _ => simp at hpeq
        | pair p₁ p₂ =>
          simp only [Subst.apply_pair, Term.nf_pair, Term.pair.injEq] at hpeq
          exact ⟨p₁, p₂, rfl, hpeq.1, hpeq.2⟩
      rcases hp_pair with ⟨p₁, p₂, rfl, rfl, rfl⟩
      have hp₁C : p₁ ∈ T_p := mem_constSet_trans hpC (by
        rw [Term.subterms_pair]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hp₂C : p₂ ∈ T_p := mem_constSet_trans hpC (by
        rw [Term.subterms_pair]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have haZ : zap zero Tset (Term.nf zero (σ.apply p₁)) ∈ Z :=
        Finset.mem_image.mpr ⟨_, Subst.mem_nfApplySet.mpr ⟨p₁, hp₁C, rfl⟩, rfl⟩
      have hbZ : zap zero Tset (Term.nf zero (σ.apply p₂)) ∈ Z :=
        Finset.mem_image.mpr ⟨_, Subst.mem_nfApplySet.mpr ⟨p₂, hp₂C, rfl⟩, rfl⟩
      rw [Term.subterms_pair]
      exact Finset.insert_subset huZ
        (Finset.union_subset (ih _ (by omega) haZ) (ih _ (by omega) hbZ))
    | senc a b =>
      simp only [Term.treeSize_senc] at hsz
      rcases exists_typed_preimage_of_zap_standard_ne_zero (t := .senc a b) hvnorm hvg trivial
        (by simp) hvu with ⟨w, hwstd, hwnorm, hwT, hwz⟩
      have hsenc : ∃ v₁ v₂, w = .senc v₁ v₂ ∧ zap zero Tset v₁ = a ∧ zap zero Tset v₂ = b := by
        cases w with
        | var _ => simp at hwz
        | name _ => rw [zap_name] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pk _ => rw [zap_pk] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pair _ _ =>
          rw [zap_pair, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | senc v₁ v₂ =>
          rw [zap_senc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte, Term.senc.injEq] at hwz
          exact ⟨v₁, v₂, rfl, hwz.1, hwz.2⟩
        | aenc _ _ =>
          rw [zap_aenc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | xor _ => exact absurd hwstd (by simp)
      rcases hsenc with ⟨v₁, v₂, rfl, rfl, rfl⟩
      rcases mem_typedSet.mp hwT with ⟨p, hpD, hpeq⟩
      rcases mem_stdNonVarSet.mp hpD with ⟨hpC, hpstd, hpnv⟩
      have hp_senc : ∃ p₁ p₂, p = .senc p₁ p₂ ∧
          Term.nf zero (σ.apply p₁) = v₁ ∧ Term.nf zero (σ.apply p₂) = v₂ := by
        cases p with
        | var _ => exact absurd trivial hpnv
        | xor _ => exact absurd hpstd (by simp)
        | name _ | pk _ | pair _ _ | aenc _ _ => simp at hpeq
        | senc p₁ p₂ =>
          simp only [Subst.apply_senc, Term.nf_senc, Term.senc.injEq] at hpeq
          exact ⟨p₁, p₂, rfl, hpeq.1, hpeq.2⟩
      rcases hp_senc with ⟨p₁, p₂, rfl, rfl, rfl⟩
      have hp₁C : p₁ ∈ T_p := mem_constSet_trans hpC (by
        rw [Term.subterms_senc]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hp₂C : p₂ ∈ T_p := mem_constSet_trans hpC (by
        rw [Term.subterms_senc]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have haZ : zap zero Tset (Term.nf zero (σ.apply p₁)) ∈ Z :=
        Finset.mem_image.mpr ⟨_, Subst.mem_nfApplySet.mpr ⟨p₁, hp₁C, rfl⟩, rfl⟩
      have hbZ : zap zero Tset (Term.nf zero (σ.apply p₂)) ∈ Z :=
        Finset.mem_image.mpr ⟨_, Subst.mem_nfApplySet.mpr ⟨p₂, hp₂C, rfl⟩, rfl⟩
      rw [Term.subterms_senc]
      exact Finset.insert_subset huZ
        (Finset.union_subset (ih _ (by omega) haZ) (ih _ (by omega) hbZ))
    | aenc a key =>
      simp only [Term.treeSize_aenc] at hsz
      rcases exists_typed_preimage_of_zap_standard_ne_zero (t := .aenc a key) hvnorm hvg trivial
        (by simp) hvu with ⟨w, hwstd, hwnorm, hwT, hwz⟩
      have haenc : ∃ v₁, w = .aenc v₁ key ∧ zap zero Tset v₁ = a := by
        cases w with
        | var _ => simp at hwz
        | name _ => rw [zap_name] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pk _ => rw [zap_pk] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | pair _ _ =>
          rw [zap_pair, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | senc _ _ =>
          rw [zap_senc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
        | aenc v₁ key' =>
          rw [zap_aenc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte, Term.aenc.injEq] at hwz
          rcases hwz with ⟨rfl, rfl⟩; exact ⟨v₁, rfl, rfl⟩
        | xor _ => exact absurd hwstd (by simp)
      rcases haenc with ⟨v₁, rfl, rfl⟩
      have ⟨hpkT, hkT⟩ : Term.pk key ∈ Tset ∧ Term.name (keyToName key) ∈ Tset :=
        (typedSet_key_closure (zero := zero) (keyToName := keyToName) (secret := secret)
          (prot := prot) (sessions := sessions) (ξ := ξ) (σ := σ)).2 v₁ key hwT
      rcases mem_typedSet.mp hwT with ⟨p, hpD, hpeq⟩
      rcases mem_stdNonVarSet.mp hpD with ⟨hpC, hpstd, hpnv⟩
      have hp_aenc : ∃ p₁, p = .aenc p₁ key ∧ Term.nf zero (σ.apply p₁) = v₁ := by
        cases p with
        | var _ => exact absurd trivial hpnv
        | xor _ => exact absurd hpstd (by simp)
        | name _ | pk _ | pair _ _ | senc _ _ => simp at hpeq
        | aenc p₁ key' =>
          simp only [Subst.apply_aenc, Term.nf_aenc, Term.aenc.injEq] at hpeq
          rcases hpeq with ⟨h1, rfl⟩; exact ⟨p₁, rfl, h1⟩
      rcases hp_aenc with ⟨p₁, rfl, rfl⟩
      have hp₁C : p₁ ∈ T_p :=
        mem_constSet_trans hpC (by simp [Term.subterms_aenc, Term.self_mem_subterms])
      have hpkC : Term.pk key ∈ T_p := mem_constSet_trans hpC (by simp [Term.subterms_aenc])
      have hkC : Term.name (keyToName key) ∈ T_p :=
        mem_constSet_trans hpC (by simp [Term.subterms_aenc])
      have haZ : zap zero Tset (Term.nf zero (σ.apply p₁)) ∈ Z :=
        Finset.mem_image.mpr ⟨_, Subst.mem_nfApplySet.mpr ⟨p₁, hp₁C, rfl⟩, rfl⟩
      have hpkZ : Term.pk key ∈ Z := by
        refine Finset.mem_image.mpr ⟨.pk key,
          Subst.mem_nfApplySet.mpr ⟨.pk key, hpkC, by simp⟩, ?_⟩
        rw [zap_pk]; exact ite_eq_left_iff.mpr (fun h => absurd hpkT h)
      have hkZ : Term.name (keyToName key) ∈ Z := by
        refine Finset.mem_image.mpr ⟨.name (keyToName key),
          Subst.mem_nfApplySet.mpr ⟨.name (keyToName key), hkC, by simp⟩, ?_⟩
        rw [zap_name]; exact ite_eq_left_iff.mpr (fun h => absurd hkT h)
      rw [Term.subterms_aenc]
      exact Finset.insert_subset huZ
        (Finset.insert_subset hpkZ (Finset.insert_subset hkZ (ih _ (by omega) haZ)))
    | xor ls =>
      rw [Term.subterms_xor_eq]
      refine Finset.insert_subset huZ ?_
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨f, hf_fin, hsf⟩
      have hf : f ∈ (Term.xor ls).factors := Multiset.mem_toFinset.mp hf_fin
      have hlt : f.treeSize < (Term.xor ls).treeSize := Term.treeSize_lt_xor_of_mem_factors hf
      have hf_mem_sf : f ∈ Term.stdFactors zero (.xor ls) := by
        have hunorm : Term.IsNormalized zero (.xor ls) := hvu ▸ isNormalized_zap zero Tset _
        exact (Term.mem_factors_iff_mem_stdFactors hunorm (by simp)).mp hf
      have hfZ : f ∈ Z := by
        cases hv_eq : Term.nf zero (σ.apply t) with
        | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
          have hstd_z : (zap zero Tset (Term.nf zero (σ.apply t))).IsStandard := by
            rw [hv_eq]; exact zap_isStandard_of_isStandard trivial
          rw [hvu] at hstd_z; exact absurd hstd_z (by simp)
        | xor ts =>
          rw [hv_eq, zap_xor] at hvu
          have hspec := Term.isNormalized_xor_spec (hv_eq ▸ hvnorm)
          have hsf_eq := congrArg (Term.stdFactors zero) hvu
          rw [Term.stdFactors_nf_xor] at hsf_eq
          rw [← hsf_eq] at hf_mem_sf
          rcases mem_nfXorSet_exists_ss hf_mem_sf with ⟨u', hu', hfu'⟩
          rcases List.mem_map.mp hu' with ⟨w, hw, rfl⟩
          have hwsp := hspec.2.2.1 w hw
          have hwz_norm := isNormalized_zap zero Tset w
          have hwz_std := zap_isStandard_of_isStandard (zero := zero) (Tset := Tset) hwsp.1
          rw [hwz_norm.nf_eq] at hfu'
          have hwz_nz : zap zero Tset w ≠ .name zero := fun h => by
            rw [h, Term.stdFactors_name_zero] at hfu'; exact Finset.notMem_empty f hfu'
          rw [Term.stdFactors_of_standard_ne_zero hwz_std hwz_nz, Finset.mem_singleton] at hfu'
          have hwg : w.IsGround := by
            have hwf : w ∈ (Term.xor ts).factors := by
              rw [Term.mem_factors_iff_mem_stdFactors (hv_eq ▸ hvnorm) (by simp), hspec.2.2.2]
              exact List.mem_toFinset.mpr hw
            have hvg' : (Term.xor ts).IsGround := hv_eq ▸ hvg
            simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hvg' ⊢
            intro x hx; exact hvg' x (Term.vars_subset_of_mem_factors hwf hx)
          rcases exists_typed_preimage_of_zap_standard_ne_zero hwsp.2.2 hwg
            (hfu' ▸ hwz_std) (hfu' ▸ hwz_nz) hfu'.symm with ⟨w', _, _, hw'T, hw'z⟩
          rcases mem_typedSet.mp hw'T with ⟨p, hpD, rfl⟩
          exact Finset.mem_image.mpr
            ⟨_, Subst.mem_nfApplySet.mpr ⟨p, (mem_stdNonVarSet.mp hpD).1, rfl⟩, hw'z⟩
      exact ih f (by omega) hfZ hsf

/-- **Theorem `thm:vintsub-small`** (`main.tex:745–753`), under repaired `zap`:
`‖σ*‖ ≤ |T_p|`. -/
theorem thm_vintsub_small {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ) :
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    (smallSubst zero Tset σ).dagSize keyToName ≤
      (constSet keyToName secret prot sessions ξ).card := by
  intro Tset
  let T_p := constSet keyToName secret prot sessions ξ
  let Z := (σ.nfApplySet zero T_p).image (zap zero Tset)
  have hsub : Term.subtermsSet keyToName
      ((smallSubst zero Tset σ).dom.image (smallSubst zero Tset σ).toFun) ⊆ Z := by
    intro w hw
    rcases Term.mem_subtermsSet.mp hw with ⟨u, hu, hwu⟩
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [smallSubst_dom] at hx
    rw [smallSubst_toFun_of_mem hx] at hwu
    have hxC : Term.var x ∈ T_p := by
      rw [hrun.2.2.2.2.2.1] at hx
      rcases Term.mem_varsSet.mp hx with ⟨t, ht, hxt⟩
      exact mem_constSet_trans (stepTerms_subset_constSet _ _ _ _ _ ht)
        (Term.var_mem_subterms_of_mem_vars hxt)
    have huZ : zap zero Tset (σ.toFun x) ∈ Z := by
      refine Finset.mem_image.mpr ⟨σ.toFun x, ?_, rfl⟩
      refine Subst.mem_nfApplySet.mpr ⟨.var x, hxC, ?_⟩
      rw [Subst.apply_var, (hrun.2.2.2.1 x hx).nf_eq]
    exact lem_stzapnfintsub hprot hrun _ huZ hwu
  have hcard_nf : (σ.nfApplySet zero T_p).card ≤ T_p.card := by
    have heq : σ.nfApplySet zero T_p = T_p.image (fun t => Term.nf zero (σ.apply t)) := by
      ext w; simp [Subst.mem_nfApplySet]
    rw [heq]; exact Finset.card_image_le
  rw [Subst.dagSize_eq]
  calc
    (Term.subtermsSet keyToName
      ((smallSubst zero Tset σ).dom.image (smallSubst zero Tset σ).toFun)).card
        ≤ Z.card := Finset.card_le_card hsub
    _ ≤ (σ.nfApplySet zero T_p).card := Finset.card_image_le
    _ ≤ T_p.card := hcard_nf

/-- Strong DAG bound for the entire evaluated protocol under `σ*`:
`|st(nf(T_p σ*))| ≤ |T_p|`. -/
theorem subterms_nf_constSet_smallSubst_card_le {k : ℕ} {zero : N} {keyToName : K ↪ N}
    {secret : N} {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ) :
    let T_p := constSet keyToName secret prot sessions ξ
    let Tset := typedSet zero keyToName secret prot sessions ξ σ
    (Term.subtermsSet keyToName ((smallSubst zero Tset σ).nfApplySet zero T_p)).card ≤
      T_p.card := by
  intro T_p Tset
  let Z := (σ.nfApplySet zero T_p).image (zap zero Tset)
  have hsub : Term.subtermsSet keyToName ((smallSubst zero Tset σ).nfApplySet zero T_p) ⊆ Z := by
    intro w hw
    rcases Term.mem_subtermsSet.mp hw with ⟨u, hu, hwu⟩
    rcases Subst.mem_nfApplySet.mp hu with ⟨t, htC, rfl⟩
    rw [lem_sigmastart_zapt hprot hrun htC] at hwu
    have huZ : zap zero Tset (Term.nf zero (σ.apply t)) ∈ Z :=
      Finset.mem_image.mpr ⟨_, Subst.mem_nfApplySet.mpr ⟨t, htC, rfl⟩, rfl⟩
    exact lem_stzapnfintsub hprot hrun _ huZ hwu
  have hcard_nf : (σ.nfApplySet zero T_p).card ≤ T_p.card := by
    have heq : σ.nfApplySet zero T_p = T_p.image (fun t => Term.nf zero (σ.apply t)) := by
      ext w; simp [Subst.mem_nfApplySet]
    rw [heq]; exact Finset.card_image_le
  calc
    (Term.subtermsSet keyToName ((smallSubst zero Tset σ).nfApplySet zero T_p)).card
        ≤ Z.card := Finset.card_le_card hsub
    _ ≤ (σ.nfApplySet zero T_p).card := Finset.card_image_le
    _ ≤ T_p.card := hcard_nf

/-- Name bound for `σ*`: every name `a` occurring as a subterm of `σ*(x)` (for `x ∈ dom(σ)`)
either equals `zero` or already belongs to `constSet`. Used to bound the bit-length of the NP
attack witness in `InsecurityNP.lean`. -/
theorem names_smallSubst_subset {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {x : V} (hx : x ∈ σ.dom) {a : N}
    (ha : Term.name a ∈ Term.subterms keyToName
      ((smallSubst zero (typedSet zero keyToName secret prot sessions ξ σ) σ).toFun x)) :
    a = zero ∨ Term.name a ∈ constSet keyToName secret prot sessions ξ := by
  let T_p := constSet keyToName secret prot sessions ξ
  let Tset := typedSet zero keyToName secret prot sessions ξ σ
  let Z := (σ.nfApplySet zero T_p).image (zap zero Tset)
  by_cases ha0 : a = zero
  · exact Or.inl ha0
  · right
    have hxC : Term.var x ∈ T_p := by
      rw [hrun.2.2.2.2.2.1] at hx
      rcases Term.mem_varsSet.mp hx with ⟨t, ht, hxt⟩
      exact mem_constSet_trans (stepTerms_subset_constSet _ _ _ _ _ ht)
        (Term.var_mem_subterms_of_mem_vars hxt)
    rw [smallSubst_toFun_of_mem hx] at ha
    have huZ : zap zero Tset (σ.toFun x) ∈ Z := by
      refine Finset.mem_image.mpr ⟨σ.toFun x, ?_, rfl⟩
      refine Subst.mem_nfApplySet.mpr ⟨.var x, hxC, ?_⟩
      rw [Subst.apply_var, (hrun.2.2.2.1 x hx).nf_eq]
    have haZ : Term.name a ∈ Z := lem_stzapnfintsub hprot hrun _ huZ ha
    rcases Finset.mem_image.mp haZ with ⟨v, hv, hva⟩
    rcases Subst.mem_nfApplySet.mp hv with ⟨t, htC, rfl⟩
    have hvnorm : Term.IsNormalized zero (Term.nf zero (σ.apply t)) := Term.isNormalized_nf zero _
    have hvg : (Term.nf zero (σ.apply t)).IsGround :=
      nf_apply_isGround_of_mem_constSet hprot hrun htC
    rcases exists_typed_preimage_of_zap_standard_ne_zero (t := .name a) hvnorm hvg trivial
      (by simp [ha0]) hva with ⟨w, hwstd, hwnorm, hwT, hwz⟩
    have hwa : w = .name a := by
      cases w with
      | var _ => simp at hwz
      | name b => rw [zap_name] at hwz; simp only [hwT, ↓reduceIte] at hwz; exact hwz
      | pk _ => rw [zap_pk] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
      | pair _ _ =>
        rw [zap_pair, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
      | senc _ _ =>
        rw [zap_senc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
      | aenc _ _ =>
        rw [zap_aenc, hwnorm.nf_eq] at hwz; simp only [hwT, ↓reduceIte] at hwz; simp at hwz
      | xor _ => exact absurd hwstd (by simp)
    subst hwa
    rcases mem_typedSet.mp hwT with ⟨p, hpD, hpeq⟩
    rcases mem_stdNonVarSet.mp hpD with ⟨hpC, hpstd, hpnv⟩
    cases p with
    | var _ => exact absurd trivial hpnv
    | xor _ => exact absurd hpstd (by simp)
    | pk _ | pair _ _ | senc _ _ | aenc _ _ => simp at hpeq
    | name b =>
      simp only [Subst.apply_name, Term.nf_name, Term.name.injEq] at hpeq
      subst hpeq; exact hpC

end SmallSubst

end Papers.arxiv_2506_24072
