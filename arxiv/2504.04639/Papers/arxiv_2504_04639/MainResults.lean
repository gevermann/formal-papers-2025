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

public import Papers.arxiv_2504_04639.AIPGrid
public import Papers.arxiv_2504_04639.BLPAIP
public import Papers.arxiv_2504_04639.Cyclic
public import Papers.arxiv_2504_04639.WNU

/-!
# Main Algorithmic & Algebraic Results and Non-Vacuity Witnesses

This module assembles the top-level theorems of Larrauri (`arXiv:2504.04639`):

- `th_main_algorithmic` (**Main algorithmic result**, `main.tex:308-310`): for every relaxation
  algorithm `Q ∈ {AIP, BLP, BLP+AIP}`, the rounding family `sPCSP_Q(A, B)` over templates in
  `S^Q_5` is `TFNP`-hard and `S^Q_k` (`k ≥ 5`, in fact `k ≥ 2` for `AIP`/`BLP`) is undecidable.
- `th_minor_identities_main` (**Theorem `th:minor_identities_main`**, `main.tex:325-328`):
  all eight undecidability results for cyclic polymorphisms (1)(i–iv) and weak near-unanimity
  polymorphisms (2)(i–iv) stated directly over arbitrary-signature `EncodedTemplate`s with
  `T.sizeA ≤ 3` and `T.IsValid`.
- `nonvacuous_relaxTemplateSet` and `nonvacuous_sPCSPRelax`: unconditional non-degenerate
  (`sizeA = 2`, `sizeB = 2`) witnesses showing that `RelaxTemplateSet Q k` (`k ≥ 2`) and
  `sPCSPRelax Q A B` are genuinely inhabited for every `Q : RelaxAlg`.
-/

public section

namespace Papers.arxiv_2504_04639

section MainResults

/-- Lift undecidability of `M_Q → Pol(K_r^h, B)` to `RelaxTemplateSet Q k` for every `k ≥ r`. -/
theorem undecidable_relaxTemplateSet_of_complete_ge {Q : RelaxAlg} {r h : ℕ+} {k : ℕ}
    (hrk : r.val ≤ k) (hM1 : Nonempty ((relaxMinion Q).Elem 1))
    (hUndec : ¬ ComputablePred (fun B : FinRelStruct (completeSig r h) =>
      HasMinionHom (relaxMinion Q) (polMinion (completeStruct r h).toRelStruct B.toRelStruct))) :
    ¬ ComputablePred (RelaxTemplateSet Q k) := by
  intro hDec
  apply hUndec
  refine ComputablePred.computable_of_manyOneReducible
    ⟨completeTemplateToEncoded r h, (primrec_completeTemplateToEncoded r h).to_comp, fun B => ?_⟩
    hDec
  rw [relaxTemplateSet_iff, completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
  have hIso := polMinion_completeTemplateToEncoded_iso r h B
  have hHomIff : HasMinionHom (relaxMinion Q)
        (polMinion (completeStruct r h).toRelStruct B.toRelStruct) ↔
      HasMinionHom (relaxMinion Q)
        (polMinion (completeTemplateToEncoded r h B).leftStruct.toRelStruct
          (completeTemplateToEncoded r h B).rightStruct.toRelStruct) :=
    ⟨fun ⟨H⟩ => ⟨hIso.toHom.comp H⟩, fun ⟨H⟩ => ⟨hIso.symm.toHom.comp H⟩⟩
  rw [← hHomIff]
  constructor
  · intro hMP
    refine ⟨hrk, ?_, hMP⟩
    obtain ⟨f⟩ := hM1
    obtain ⟨H⟩ := hMP
    let p := H.toFun f
    exact ⟨⟨fun a => p.toFun (fun _ => a),
      fun R t ht => p.map_rel R (fun i _ => t i) (fun _ => ht)⟩⟩
  · exact fun h => h.2.2

/-- **Main algorithmic result** (`main.tex:308-310`): for every relaxation algorithm
`Q ∈ {AIP, BLP, BLP+AIP}`:
1. There exist `r, h : ℕ+` with `r ≤ 5` such that the family of rounding problems
   `sPCSP_Q(K_r^h, B)` over templates `(K_r^h, B)` solved by `Q` is `TFNP`-hard; and
2. For every `k ≥ 5`, the meta-problem `S^Q_k` (`RelaxTemplateSet Q k`) of deciding whether a
   finite template `(A, B)` with `|A| ≤ k` is solved by `Q` is undecidable. -/
theorem th_main_algorithmic (Q : RelaxAlg) :
    (∃ (r h : ℕ+), r.val ≤ 5 ∧
      TFNPHardFamily
        (ι := { B : FinRelStruct (completeSig r h) //
          HasMinionHom (relaxMinion Q)
            (polMinion (completeStruct r h).toRelStruct B.toRelStruct) })
        (fun _ => FinRelStruct (completeSig r h))
        (fun _ => encFinRelStruct (completeSig r h))
        (fun B => sPCSPRelax Q (completeStruct r h) B.val)) ∧
    ∀ k : ℕ, 5 ≤ k → ¬ ComputablePred (RelaxTemplateSet Q k) := by
  cases Q with
  | aip =>
    have hfe : FinitelyEquivalent (globalStruct aipGridInterp) gridStruct := fun J =>
      ⟨fun ⟨F⟩ => ⟨aipGridProj.comp F⟩, fun ⟨F⟩ => ⟨aipGridEmbed.comp F⟩⟩
    have hUndec := undecidable_minionHom_of_interpretation aipGridDesc_isFinite
      not_computablePred_homSet_grid aipGridInterp_isInternal hfe (by decide : (2 : ℕ+) ≤ 5)
      (fun k => match k with
        | ⟨0, _⟩ => by change (2 : ℕ+) ≤ 2; decide
        | ⟨1, _⟩ => by change (2 : ℕ+) ≤ 2; decide) (by decide)
    exact ⟨⟨4, 5, by decide, th_AIP_main.1⟩, fun k hk =>
      undecidable_relaxTemplateSet_of_complete_ge (r := 2) (h := 5) (by change 2 ≤ k; omega)
        aipMinion_elem1_nonempty hUndec⟩
  | blp =>
    have hfe : FinitelyEquivalent (globalStruct blpGridInterp) gridStruct := fun J =>
      ⟨fun ⟨F⟩ => ⟨blpGridProj.comp F⟩, fun ⟨F⟩ => ⟨blpGridEmbed.comp F⟩⟩
    have hUndec := undecidable_minionHom_of_interpretation blpGridDesc_isFinite
      not_computablePred_homSet_grid blpGridInterp_isInternal hfe (by decide : (2 : ℕ+) ≤ 5)
      (fun k => match k with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => by change (2 : ℕ+) ≤ 2; decide)
      (by decide)
    exact ⟨⟨5, 6, by decide, th_BLP_main.1⟩, fun k hk =>
      undecidable_relaxTemplateSet_of_complete_ge (r := 2) (h := 5) (by change 2 ≤ k; omega)
        blpMinion_elem1_nonempty hUndec⟩
  | blpAip =>
    have hUndec := undecidable_minionHom_of_interpretation blpAipSuperDesc_isFinite
      not_computablePred_homSet_superGrid blpAipSuperInterp_isInternal
      blpAipSuperInterp_finitelyEquivalent (by decide : (5 : ℕ+) ≤ 6)
      blpAipSuperDesc_ar_le_five (by decide)
    exact ⟨⟨5, 6, by decide, th_BLP_AIP_main.1⟩, fun k hk =>
      undecidable_relaxTemplateSet_of_complete_ge (r := 5) (h := 6) (by change 5 ≤ k; omega)
        blpAipMinion_elem1_nonempty hUndec⟩

private theorem iso_cyclic_iff {M N : Minion} (e : MinionIso M N) (n : ℕ+) :
    (∃ f : M.Elem n, M.IsCyclic f) ↔ (∃ g : N.Elem n, N.IsCyclic g) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨e.toHom.toFun f, e.toHom.map_isCyclic hf⟩
  · rintro ⟨g, hg⟩
    exact ⟨e.symm.toHom.toFun g, e.symm.toHom.map_isCyclic hg⟩

private theorem iso_wnu_iff {M N : Minion} (e : MinionIso M N) (n : ℕ+) :
    (∃ f : M.Elem n, M.IsWNU f) ↔ (∃ g : N.Elem n, N.IsWNU g) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.toHom.toFun f, fun i j => ?_⟩
    rw [← e.toHom.map_minor, ← e.toHom.map_minor, hf i j]
  · rintro ⟨g, hg⟩
    refine ⟨e.symm.toHom.toFun g, fun i j => ?_⟩
    rw [← e.symm.toHom.map_minor, ← e.symm.toHom.map_minor, hg i j]

private theorem hasHom_of_pol {sig : RelSig} {A B : RelStruct sig} {n : ℕ+}
    (p : (polMinion A B).Elem n) : HasHom A B :=
  ⟨⟨fun a => p.toFun (fun _ => a), fun R t ht => p.map_rel R (fun i _ => t i) (fun _ => ht)⟩⟩

/-- **Theorem `th:minor_identities_main`** (`main.tex:325-328`):
Given an input finite template `T = (A, B)` (`EncodedTemplate`) with `|A| ≤ 3` and `A → B`,
each of the following eight decision problems is undecidable:
- (1) whether `Pol(A, B)` contains a cyclic polymorphism of
  (i) all prime arities, (ii) any arity `≥ 2`, (iii) all but finitely many prime arities, or
  (iv) infinitely many prime arities; and
- (2) whether `Pol(A, B)` contains a WNU polymorphism of
  (i) all arities `k ≥ 3`, (ii) any arity `k ≥ 3`, (iii) all but finitely many arities `k ≥ 3`, or
  (iv) infinitely many arities `k ≥ 3`. -/
theorem th_minor_identities_main :
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∀ (p : ℕ) (hp : Nat.Prime p),
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨p, hp.pos⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsCyclic f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∃ (n : ℕ+), 2 ≤ (n : ℕ) ∧
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem n,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsCyclic f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∃ N : ℕ, ∀ (p : ℕ) (hp : Nat.Prime p), N ≤ p →
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨p, hp.pos⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsCyclic f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∀ N : ℕ, ∃ (p : ℕ) (hp : Nat.Prime p), N ≤ p ∧
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨p, hp.pos⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsCyclic f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∀ (k : ℕ) (hk : 3 ≤ k),
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsWNU f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∃ (k : ℕ) (hk : 3 ≤ k),
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsWNU f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∃ N : ℕ, ∀ (k : ℕ) (hk : 3 ≤ k), N ≤ k →
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsWNU f)) ∧
    (¬ ComputablePred (fun T : EncodedTemplate =>
      T.sizeA ≤ 3 ∧ T.IsValid ∧
      ∀ N : ℕ, ∃ (k : ℕ) (hk : 3 ≤ k), N ≤ k ∧
        ∃ f : (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion T.leftStruct.toRelStruct T.rightStruct.toRelStruct).IsWNU f)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hDec
    apply undecidable_cyclic_all_primes
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 5, (primrec_completeTemplateToEncoded 3 5).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 5 B
    constructor
    · rintro ⟨hV, hAll⟩
      exact ⟨le_rfl, hV, fun p hp => (iso_cyclic_iff hIso ⟨p, hp.pos⟩).mp (hAll p hp)⟩
    · rintro ⟨_, hV, hAll⟩
      exact ⟨hV, fun p hp => (iso_cyclic_iff hIso ⟨p, hp.pos⟩).mpr (hAll p hp)⟩
  · intro hDec
    apply undecidable_cyclic_exists
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 5, (primrec_completeTemplateToEncoded 3 5).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 5 B
    constructor
    · rintro ⟨n, hn, g, hg⟩
      exact ⟨le_rfl, hasHom_of_pol g, n, hn, (iso_cyclic_iff hIso n).mp ⟨g, hg⟩⟩
    · rintro ⟨_, _, n, hn, hC⟩
      exact ⟨n, hn, (iso_cyclic_iff hIso n).mpr hC⟩
  · intro hDec
    apply undecidable_cyclic_all_but_finitely_many_primes
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 5, (primrec_completeTemplateToEncoded 3 5).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 5 B
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes N
      obtain ⟨g, _⟩ := hN p hp hge
      exact ⟨le_rfl, hasHom_of_pol g, N, fun q hq hqg =>
        (iso_cyclic_iff hIso ⟨q, hq.pos⟩).mp (hN q hq hqg)⟩
    · rintro ⟨_, _, N, hN⟩
      exact ⟨N, fun q hq hqg => (iso_cyclic_iff hIso ⟨q, hq.pos⟩).mpr (hN q hq hqg)⟩
  · intro hDec
    apply undecidable_cyclic_infinitely_many_primes
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 5, (primrec_completeTemplateToEncoded 3 5).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 5 B
    constructor
    · intro hInf
      obtain ⟨p, hp, _, g, _⟩ := hInf 0
      exact ⟨le_rfl, hasHom_of_pol g, fun N => by
        obtain ⟨q, hq, hqg, hC⟩ := hInf N
        exact ⟨q, hq, hqg, (iso_cyclic_iff hIso ⟨q, hq.pos⟩).mp hC⟩⟩
    · rintro ⟨_, _, hInf⟩ N
      obtain ⟨q, hq, hqg, hC⟩ := hInf N
      exact ⟨q, hq, hqg, (iso_cyclic_iff hIso ⟨q, hq.pos⟩).mpr hC⟩
  · intro hDec
    apply undecidable_wnu_all
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 4, (primrec_completeTemplateToEncoded 3 4).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 4 B
    constructor
    · rintro ⟨hV, hAll⟩
      exact ⟨le_rfl, hV, fun k hk => (iso_wnu_iff hIso ⟨k, by omega⟩).mp (hAll k hk)⟩
    · rintro ⟨_, hV, hAll⟩
      exact ⟨hV, fun k hk => (iso_wnu_iff hIso ⟨k, by omega⟩).mpr (hAll k hk)⟩
  · intro hDec
    apply undecidable_wnu_exists
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 4, (primrec_completeTemplateToEncoded 3 4).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 4 B
    constructor
    · rintro ⟨k, hk, g, hg⟩
      exact ⟨le_rfl, hasHom_of_pol g, k, hk, (iso_wnu_iff hIso ⟨k, by omega⟩).mp ⟨g, hg⟩⟩
    · rintro ⟨_, _, k, hk, hW⟩
      exact ⟨k, hk, (iso_wnu_iff hIso ⟨k, by omega⟩).mpr hW⟩
  · intro hDec
    apply undecidable_wnu_all_but_finitely_many
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 4, (primrec_completeTemplateToEncoded 3 4).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 4 B
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨g, _⟩ := hN (max N 3) (le_max_right N 3) (le_max_left N 3)
      exact ⟨le_rfl, hasHom_of_pol g, N, fun k hk hkg =>
        (iso_wnu_iff hIso ⟨k, by omega⟩).mp (hN k hk hkg)⟩
    · rintro ⟨_, _, N, hN⟩
      exact ⟨N, fun k hk hkg => (iso_wnu_iff hIso ⟨k, by omega⟩).mpr (hN k hk hkg)⟩
  · intro hDec
    apply undecidable_wnu_infinitely_many
    refine ComputablePred.computable_of_manyOneReducible
      ⟨completeTemplateToEncoded 3 4, (primrec_completeTemplateToEncoded 3 4).to_comp, fun B => ?_⟩
      hDec
    rw [completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
    have hIso := polMinion_completeTemplateToEncoded_iso 3 4 B
    constructor
    · intro hInf
      obtain ⟨k, hk, _, g, _⟩ := hInf 0
      exact ⟨le_rfl, hasHom_of_pol g, fun N => by
        obtain ⟨m, hm, hmg, hW⟩ := hInf N
        exact ⟨m, hm, hmg, (iso_wnu_iff hIso ⟨m, by omega⟩).mp hW⟩⟩
    · rintro ⟨_, _, hInf⟩ N
      obtain ⟨m, hm, hmg, hW⟩ := hInf N
      exact ⟨m, hm, hmg, (iso_wnu_iff hIso ⟨m, by omega⟩).mpr hW⟩

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-degenerate 2-element complete-signature structure `B_const` containing the constant-0 tuple
(and in fact all tuples of `Fin 2`), providing a non-trivial template `(K_2^2, B_const)` with
`|A| = |B| = 2`. -/
def witnessRightStruct : FinRelStruct (completeSig 2 2) where
  size := 2
  rels _ := [fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩]

/-- Unconditional non-vacuity of `RelaxTemplateSet Q k`: for every relaxation algorithm
`Q ∈ {AIP, BLP, BLP+AIP}` and `k ≥ 2`, there is a non-degenerate valid template `T` with
`T.sizeA = 2`, `T.sizeB = 2`, and nonempty relations in `RelaxTemplateSet Q k`. -/
theorem nonvacuous_relaxTemplateSet (Q : RelaxAlg) (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : EncodedTemplate, T.sizeA = 2 ∧ T.sizeB = 2 ∧ RelaxTemplateSet Q k T := by
  let B := witnessRightStruct
  refine ⟨completeTemplateToEncoded 2 2 B, rfl, rfl, ?_⟩
  rw [relaxTemplateSet_iff, completeTemplateToEncoded_sizeA, completeTemplateToEncoded_valid_iff]
  let hConstPol : ∀ n : ℕ+, (polMinion (completeStruct 2 2).toRelStruct B.toRelStruct).Elem n :=
    fun n =>
      { toFun := fun _ => ⟨0, by decide⟩
        map_rel := fun R t _ => by
          cases R
          exact List.mem_cons_self }
  have hHomM : HasMinionHom (relaxMinion Q)
      (polMinion (completeStruct 2 2).toRelStruct B.toRelStruct) :=
    ⟨{ toFun := fun {_} _ => hConstPol _
       map_minor := fun _ _ => by apply RelHom.ext; funext _; rfl }⟩
  have hIso := polMinion_completeTemplateToEncoded_iso 2 2 B
  exact ⟨hk, hasHom_of_pol (hConstPol 1), ⟨hIso.toHom.comp hHomM.some⟩⟩

/-- Unconditional non-vacuity of `sPCSPRelax Q`: for every relaxation algorithm
`Q ∈ {AIP, BLP, BLP+AIP}`, the non-degenerate template `(K_2^2, witnessRightStruct)`
(`|A| = |B| = 2`)
admits a genuine promised yes-instance `I = K_2^2` with an explicit valid rounding solution in
`sPCSPRelax Q (completeStruct 2 2) witnessRightStruct`. -/
theorem nonvacuous_sPCSPRelax (Q : RelaxAlg) :
    ∃ (I : FinRelStruct (completeSig 2 2)) (w : List Bool),
      I.size = 2 ∧
      (sPCSPRelax Q (completeStruct 2 2) witnessRightStruct).Promise I ∧
      (sPCSPRelax Q (completeStruct 2 2) witnessRightStruct).Sol I w := by
  let I := completeStruct 2 2
  have hM1 : Nonempty ((relaxMinion Q).Elem 1) := by
    cases Q with
    | aip => exact aipMinion_elem1_nonempty
    | blp => exact blpMinion_elem1_nonempty
    | blpAip => exact blpAipMinion_elem1_nonempty
  have hA : 0 < I.size := by decide
  have hProm : HasHom I.toRelStruct (freeStruct (relaxMinion Q) I) := by
    obtain ⟨f⟩ := hM1
    refine ⟨⟨fun a => (freeStructDomEquiv (relaxMinion Q) hA).symm
        ((relaxMinion Q).minor f (fun _ => ⟨a.val, a.isLt⟩)), fun R t ht => ?_⟩⟩
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ht
    rw [freeStruct_mem_rel_iff _ hA]
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le k) hk,
      (relaxMinion Q).minor f (fun _ => ⟨k, hk⟩), fun i => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Equiv.apply_symm_apply]
    refine (congrArg ((relaxMinion Q).minor f) (funext fun _ => Fin.ext ?_)).trans
      ((relaxMinion Q).minor_comp f _ _)
    exact congrArg Fin.val (congrFun heq.symm i)
  let H : RelHom I.toRelStruct witnessRightStruct.toRelStruct :=
    { toFun := fun _ => ⟨0, by decide⟩
      map_rel := fun R _ _ => by cases R; exact List.mem_cons_self }
  refine ⟨I, encRelHom witnessRightStruct H, rfl, ?_, H, rfl⟩
  rw [sPCSPRelax_eq_sPCSP_freeStruct Q]
  exact hProm

end MainResults

end Papers.arxiv_2504_04639
