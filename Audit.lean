/-
  Compile-Time Axiom, Kernel `Expr.foldConsts` (`0 Nat.sub`), `ciC.type == ciS.type`,
  & Challenge/Solution Parity Audit (`Audit.lean`) for Track 23B
  (`w23b_formal_parametric_weil_smith_index`).

  Palomar v0.4 `module` header compatible; enforces choice-free pure-`Init` foundations
  (`permittedAxioms = [propext, Quot.sound]`, `0 sorryAx`, `0 Classical.choice`,
  `0 Lean.ofReduceBool`, `0 Nat.sub` across ALL constants defined in `Solution`).
-/
module

import all Solution
public meta import Lean

@[expose] public section

open Lean

def expectedTheorems : List Name :=
  [ `W23B.WeilIndex.primitive_basis_saturation_of_left_retraction
  , `W23B.WeilIndex.deligne_bidegree_derivation_vanishing_and_polarization_positivity
  , `W23B.WeilIndex.anti_cm_divisor_cup_orthogonality_to_weil
  , `W23B.WeilIndex.certified_index
  , `W23B.WeilIndex.rank_deficient_correspondence_infinite_index
  , `W23B.WeilIndex.modular_obstruction
  , `W23B.WeilIndex.concat_coprime_correspondence_bezout_saturation
  , `W23B.WeilIndex.relative_nongeneration_vs_global_saturation_independence
  , `W23B.WeilIndex.dim4_cm_qm_weil_smith_and_bezout_certificates
  , `W23B.WeilIndex.dim6_cm_qm_weil_smith_and_parity_obstruction
  , `W23B.WeilIndex.dim8_qm_eightfold_weil_smith_certificates
  , `W23B.WeilIndex.hyperbolic_plane_not_gl2z_diagonal
  , `W23B.WeilIndex.lorentzian_inertia_reverse_cauchy_schwarz_and_ulc
  , `W23B.WeilIndex.k41_doubled_weil_generator_rejected
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound]

meta def exprContainsForbiddenNatSub (e : Expr) : Bool :=
  let bad1 := Name.mkStr2 "Nat" "sub"
  let bad2 := Name.mkStr2 "Nat" "instSub"
  e.foldConsts false fun nm acc => acc || nm == bad1 || nm == bad2

private def extractPublicDefsBlock (src : String) (endMarker : String) : Option String :=
  match src.splitOn "-- PART I:" with
  | [_, rest] =>
    match rest.splitOn endMarker with
    | hd :: _ => some hd
    | [] => none
  | _ => none

private def extractTheoremHeaders (src : String) : List String :=
  match src.splitOn "-- PART V:" with
  | [_, partV] =>
    let chunks := partV.splitOn "\ntheorem "
    match chunks with
    | [] => []
    | _ :: thmChunks =>
      thmChunks.map fun c =>
        match c.splitOn ":=" with
        | sig :: _ => sig
        | [] => c
  | _ => []

#eval show MetaM Unit from do
  let envS := (← getEnv).setExporting false
  let auditPath := System.FilePath.mk (← getFileName)
  let baseDir := auditPath.parent.getD (System.FilePath.mk ".")
  initSearchPath (← findSysroot)
  let sp ← searchPathRef.get
  let buildLib := baseDir / ".lake" / "build" / "lib" / "lean"
  searchPathRef.set (buildLib :: sp)
  let envCRaw ← importModules #[{ module := `Challenge, importAll := true }] {} (loadExts := false)
  let envC := envCRaw.setExporting false

  let some solModIdx := envS.getModuleIdx? `Solution
    | throwError "Missing module index for Solution"
  let some chalModIdx := envC.getModuleIdx? `Challenge
    | throwError "Missing module index for Challenge"

  let mut observedAxioms : List Name := []
  let mut badReport : List String := []
  for thm in expectedTheorems do
    let some ciS := envS.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let some ciC := envC.find? thm
      | throwError s!"Missing theorem in Challenge: {thm}"
    if ciC.levelParams != ciS.levelParams then
      throwError s!"LevelParams mismatch for {thm}: {ciC.levelParams} vs {ciS.levelParams}"
    if !(ciC.type == ciS.type) then
      throwError s!"Kernel Expr type mismatch for {thm}!"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        badReport := badReport ++ [s!"Forbidden axiom {ax} in {thm}"]
      if !observedAxioms.contains ax then
        observedAxioms := observedAxioms ++ [ax]
    match ciS with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {thm} is not a theorem!"

  let mut checkedChallengeDefs : Nat := 0
  for (nm, ciC) in envC.constants.toList do
    if envC.getModuleIdxFor? nm == some chalModIdx && !expectedTheorems.contains nm then
      checkedChallengeDefs := checkedChallengeDefs + 1
      let some ciS := envS.find? nm
        | throwError s!"Missing Challenge declaration in Solution: {nm}"
      if ciC.levelParams == ciS.levelParams then
        if !(ciC.type == ciS.type) then
          throwError s!"Kernel type mismatch on Challenge declaration {nm}!"
        if !(ciC.value? (allowOpaque := true) == ciS.value? (allowOpaque := true)) then
          throwError s!"Kernel definition-body mismatch on Challenge declaration {nm}!"
      else
        let macroScopedMatch :=
          ciC.levelParams.length == ciS.levelParams.length &&
          (ciC.levelParams.zip ciS.levelParams).all fun (pC, pS) =>
            pC.hasMacroScopes && pS.hasMacroScopes && pC.eraseMacroScopes == pS.eraseMacroScopes
        if !macroScopedMatch then
          throwError s!"LevelParams mismatch on Challenge declaration {nm}: {ciC.levelParams} vs {ciS.levelParams}"
        let lvlsS := ciS.levelParams.map Level.param
        if !(ciC.instantiateTypeLevelParams lvlsS == ciS.type) then
          throwError s!"Kernel type mismatch (after hygienic universe alignment) on {nm}!"
        let valCAligned := (ciC.value? (allowOpaque := true)).map fun v =>
          v.instantiateLevelParams ciC.levelParams lvlsS
        if !(valCAligned == ciS.value? (allowOpaque := true)) then
          throwError s!"Kernel definition-body mismatch (after hygienic universe alignment) on {nm}!"
      match ciC, ciS with
      | .inductInfo ivC, .inductInfo ivS =>
        if ivC.numParams != ivS.numParams || ivC.numIndices != ivS.numIndices ||
           ivC.ctors != ivS.ctors || ivC.isRec != ivS.isRec || ivC.isUnsafe != ivS.isUnsafe then
          throwError s!"Inductive structure mismatch between Challenge and Solution for {nm}!"
      | .ctorInfo cvC, .ctorInfo cvS =>
        if cvC.induct != cvS.induct || cvC.cidx != cvS.cidx ||
           cvC.numParams != cvS.numParams || cvC.numFields != cvS.numFields then
          throwError s!"Constructor metadata mismatch between Challenge and Solution for {nm}!"
      | _, _ => pure ()

  let mut checkedConsts : Nat := 0
  for (cname, ci) in envS.constants.toList do
    if envS.getModuleIdxFor? cname == some solModIdx then
      checkedConsts := checkedConsts + 1
      if exprContainsForbiddenNatSub ci.type then
        badReport := badReport ++ [s!"Forbidden Nat subtraction found in kernel type of {cname}"]
      if let some val := ci.value? (allowOpaque := true) then
        if exprContainsForbiddenNatSub val then
          badReport := badReport ++ [s!"Forbidden Nat subtraction found in kernel value/proof of {cname}"]
  if !badReport.isEmpty then
    throwError (String.intercalate "\n" badReport)

  let challSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let natSubTok := "Nat." ++ "sub"
  let sorryTok := "sor" ++ "ry"
  let admitTok := "adm" ++ "it"
  let nativeTok := "native_" ++ "decide"
  let classTok := "Class" ++ "ical"
  let redBoolTok := "ofReduce" ++ "Bool"

  if (challSrc.splitOn natSubTok).length > 1 || (solSrc.splitOn natSubTok).length > 1 then
    throwError "Forbidden Nat subtraction token found in Challenge.lean or Solution.lean source!"
  if (solSrc.splitOn sorryTok).length > 1 then
    throwError "Forbidden sorry token found in Solution.lean source!"
  if (challSrc.splitOn admitTok).length > 1 || (solSrc.splitOn admitTok).length > 1 then
    throwError "Forbidden admit token found in Challenge.lean or Solution.lean source!"
  if (challSrc.splitOn nativeTok).length > 1 || (solSrc.splitOn nativeTok).length > 1 then
    throwError "Forbidden native_decide token found in Challenge.lean or Solution.lean source!"
  if (challSrc.splitOn classTok).length > 1 || (solSrc.splitOn classTok).length > 1 then
    throwError "Forbidden Classical token found in Challenge.lean or Solution.lean source!"
  if (challSrc.splitOn redBoolTok).length > 1 || (solSrc.splitOn redBoolTok).length > 1 then
    throwError "Forbidden ofReduceBool token found in Challenge.lean or Solution.lean source!"

  let some challDefs := extractPublicDefsBlock challSrc "-- ============================================================================\n-- PART V:"
    | throwError "Could not extract PART I..IV block from Challenge.lean"
  let some solDefs := extractPublicDefsBlock solSrc "-- ============================================================================\n-- PRIVATE ALGEBRAIC PROOF ENGINE"
    | throwError "Could not extract PART I..IV block from Solution.lean"
  if challDefs != solDefs then
    throwError "Public definitions block (PART I..IV) mismatch between Challenge.lean and Solution.lean!"

  let challThms := extractTheoremHeaders challSrc
  let solThms := extractTheoremHeaders solSrc
  if challThms.length != expectedTheorems.length then
    throwError s!"Expected {expectedTheorems.length} theorems in Challenge.lean, found {challThms.length}"
  if challThms != solThms then
    throwError "Exported theorem names/signatures mismatch between Challenge.lean and Solution.lean!"

  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} W23B.WeilIndex theorems verified over choice-free pure Init Lean 4.36.0 (axioms={observedAxioms}, 0 sorry, 0 Classical.choice, 0 native_decide, 0 Nat.sub across {checkedConsts} Solution constants, {checkedChallengeDefs} Challenge definitions body-verified, ciC.type==ciS.type)."
