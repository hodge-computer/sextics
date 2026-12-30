# Saved real slices and cameras

Keep the view in `data/<instance-id>/` alongside the exact target. Use `slice.json` for the section and camera, `note.md` for the visualization guide and `divisor.json` for any separate tracing program.

The file `data/<instance-id>/slice.json` records the phase choices, orthonormal real four-plane, display transform, colour normalization, and camera used to visualize that instance. This is the sole source of those settings; the content builder copies them into browser records, and the browser generates the mesh from them and `F`. The projected box is fixed at ±10, and x-ray reach is 2.0.

A camera has three fields: a unit quaternion `orientation` in `[x,y,z,w]` order, a `distance`, and a three-coordinate `center`. The quaternion maps the camera's right/up/back axes into world coordinates and is the sole saved orientation. Exploration and background parallax apply rotations directly to it; reset restores the saved pose.

For atlas entries, normalize only the camera distance. Keep the chosen quaternion, center, section and display transform. Measure the union of projected triangles in a 320×200 viewport at the renderer's vertical field of view (36.5° at this aspect ratio). Count each covered pixel center once. Aim for 32% coverage, moving farther away if needed to keep every vertex in the central 90% of both viewport dimensions. Save this distance directly.

Run `python3 scripts/build-content.py` to compile the equations, then `node scripts/normalize-cameras.mjs --write` to fit every atlas entry. Append one or more instance IDs to fit a subset. The fitter uses the renderer’s full atlas meshes. It rounds the vertex constraint outward to five decimal places and, when coverage exceeds 32%, bisects at that precision, keeping the endpoint at or below the target. Run the same command with `--check` to report any outstanding changes without writing. Rebuild the content after changing the saved views.

A new slice needs `centerOriginal` and `displayScale`, the map `p = (q − centerOriginal) / displayScale` from stereographic to display coordinates, chosen so the surface inside the box lies within `|p| ≤ 1`; and `complexScale`, which normalizes the colour observable. The camera is expressed in these display coordinates, so changing them moves the view.

Meshes sample the real section obtained by intersecting the chosen four-plane with the unit sphere and the sextic, then stereographically projecting into three dimensions. Their positions and normals are floating-point presentation data. They do not prove smoothness, topology, or certificate validity.

`scripts/validate-records.py` checks consistency between the current records and saved slices. Inspect a new slice in the browser. The generator's finite grid can miss sufficiently thin features. Camera and slice choices are aesthetic decisions, independent of the mathematical target.

The browser traces denominator zeros on the surface once per scene and draws the resulting segments as the camera moves. Sampling can miss tiny loops and tangencies. Compact formulas and slice-specific factorizations can be supplied through `data/<instance-id>/divisor.json`; see [visualization maintenance](../MAINTAINING.md#visualization-maintenance). A factorization restricted to a saved plane must be regenerated if that plane or its coordinate phases change. Open instances have no displayed denominator.

Klein · rational Piola trace keeps `X0 = 0`, where `D = X1^18 * X2^12`. Sample new planes within that hyperplane to retain real divisor curves. Making `F` real-valued alone does not ensure that `D = 0` has real codimension one.

The homepage shares the section, orientation and camera center of the two One reflection targets. Its independent crop distance in [`home/slice.json`](home/slice.json) is exempt from atlas normalization. The four colours distinguish factors of the two certificate denominators on the same surface. See the [homepage guide](home/note.md).

Keep the same real section and camera across targets with the same sextic. Choose the view for the entire group and evaluate each target’s denominator independently. The `sliceIdentity` mechanism described in [the maintenance guide](../MAINTAINING.md#visualization-maintenance) checks special factorizations on a saved section.

The cross-block Two ties target with the Hesse cofactor uses `Y2 = X2` to expose the factorization `(X2^2 + Y1^2/3)^2`. Its companion retains its own section.

Off-block tie uses a section with `Y1 = X0` and matching phases `s0 = s4 = -s1`, on which its positive semidefinite denominator collapses to `2*(3*X0^2 + X1^2)^2` and cuts real curves via the exact square-root program in `data/tie-offblock-ytype-d4-strict-rational/divisor.json`. One tie retains its own unrestricted section and camera. Coupled pair restricts to `X0 = 0`, where `D = Y0^4` via `data/coupled-pair-rational-d4-strict/divisor.json`.

The three holdout targets share the section `X1 = 2Y1`, `X2 = Y2`. Both [pole-two endpoint resultants](holdout-q2/note.md) then have real equations with a common coordinate factor.

The two quadric-contact targets also share a view. The display program for `quadric-contact-broken` uses a positive multiplier on the saved section. Recheck positivity and update its slice restriction if the section changes.

Both One reflection targets use `X2 = 0` and `Y2 = 2i X0`. The two [residual factors](one-reflection/note.md) are real. The square root for the [transverse degree-408 denominator](one-reflection-y2-sector/note.md) splits into two real cubics.

The two zero-sum conditions on `symmetric-sextic-residual` split the parameter cubic. The [degree-390 tracing polynomial](symmetric-sextic-residual/note.md) is the degree-342 denominator times a factor that never vanishes on this real section.

The section `X0 = Y1 = 0` on `cyclic-triple-fano` gives a [factorization of the degree-492 weighted resultant](cyclic-triple-fano/note.md) in `X1` and `X2`. Its companion `cyclic-triple-residual` uses the same section and camera.

Three cubic decks · the K3 sector uses \(X_0=Y_1=0\) and purely imaginary \(X_2\). The [two non-coordinate factors](triple-deck-k3/note.md) are specific to this section. To recheck the exact coefficient tables, run `python3 scripts/verify-deck-grids.py --full`. The check uses only the Python standard library and can take several minutes.
