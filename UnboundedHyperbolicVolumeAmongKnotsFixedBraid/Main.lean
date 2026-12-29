/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcToCurve
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Invariants
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.PositiveWitnesses
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.AlexanderBurau
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.WrittenForms

/-!
# The five compared theorems

This module gathers the modules that prove the statements of `Challenge.lean`:
`kernel_principle_A` in `ArcToCurve`, `sharp_volume_dichotomy_B` in `Invariants`,
`positive_braid_witnesses_C` in `PositiveWitnesses`, and `whole_alexander_dichotomy_D` and
`braid_normal_subgroups_volume_dichotomy` in `AlexanderBurau`. Each takes the published theorems it
uses as hypotheses, as in `Challenge.lean`. The module `WrittenForms` relates two definitions of
`Defs.lean` to their form in the written statement.
-/
