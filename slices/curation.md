# Saved real slices and cameras

Each `slices/<instance-id>.json` records the phase choices, orthonormal real four-plane, display transform, colour normalization, and camera used to visualize that instance. This is the sole source of those settings; the content builder copies them into browser records, and the browser generates the mesh from them and `F`. The projected box is fixed at ±10, and x-ray reach is 2.0.

A camera has three fields: a unit quaternion `orientation` in `[x,y,z,w]` order, a `distance`, and a three-coordinate `center`. The quaternion maps the camera's right/up/back axes into world coordinates and is the sole saved orientation. Exploration and background parallax apply rotations directly to it; reset restores the saved pose.

For atlas entries, normalize only the camera distance. Keep the chosen quaternion, center, section and display transform. Measure the union of projected triangles in a 320×200 viewport at the renderer's vertical field of view (36.5° at this aspect ratio). Count each covered pixel center once. Aim for 32% coverage, moving farther away if needed to keep every vertex in the central 90% of both viewport dimensions. Save this distance directly.

Run `python3 scripts/build-content.py` to compile the equations, then `node scripts/normalize-cameras.mjs --write` to fit every atlas entry. Append one or more instance IDs to fit a subset. The fitter uses the renderer’s full atlas meshes. It rounds the vertex constraint outward to five decimal places and, when coverage exceeds 32%, bisects at that precision, keeping the endpoint at or below the target. Run the same command with `--check` to report any outstanding changes without writing. Rebuild the content after changing the saved views.

A new slice needs `centerOriginal` and `displayScale`, the map `p = (q − centerOriginal) / displayScale` from stereographic to display coordinates, chosen so the surface inside the box lies within `|p| ≤ 1`; and `complexScale`, which normalizes the colour observable. The camera is expressed in these display coordinates, so changing them moves the view.

Meshes sample the real section obtained by intersecting the chosen four-plane with the unit sphere and the sextic, then stereographically projecting into three dimensions. Their positions and normals are floating-point presentation data. They do not prove smoothness, topology, or certificate validity.

`scripts/validate-records.py` checks consistency between the current records and saved slices. Inspect a new slice in the browser. The generator's finite grid can miss sufficiently thin features. Camera and slice choices are aesthetic decisions, independent of the mathematical target.

The browser normally traces denominator zeros on the surface once per scene and draws the resulting segments as the camera moves. Sampling can miss tiny loops and tangencies. Compact formulas and slice-specific factorizations can be supplied through `slices/divisors/<id>.json`; see MAINTAINING.md. A factorization restricted to a saved plane must be regenerated if that plane or its coordinate phases change. Open instances have no displayed denominator.

Klein · rational Piola trace keeps `X0 = 0`, where `D = X1^18 * X2^12`. Sample new planes within that hyperplane to retain real divisor curves. Making `F` real-valued alone does not ensure that `D = 0` has real codimension one.

The homepage takes the section, orientation and camera center from the atlas entry selected in `home.json`. Its distance in that file sets an independent crop and is exempt from atlas normalization. Its four coloured curve layers illustrate the double-plane construction. A change to the section or display transform requires regenerating the homepage curves as described in MAINTAINING.md.

Targets with the same sextic share the same section and camera unless a special section is needed to display a divisor. Shared views include the two Fermat targets, the coupled Fano reflection and its complementary-character target, the cyclic triple cover and its complementary-character target, and the two conjugate Klein targets. Their accepted denominators, when available, are evaluated independently. The exact `sliceIdentity` mechanism described in MAINTAINING.md checks special factorizations on a saved section.

The cross-block Two ties target with the Hesse cofactor uses `Y2 = X2` to expose the factorization `(X2^2 + Y1^2/3)^2`. Its companion retains its own section.

Off-block tie uses a section with `Y1 = X0` and matching phases `s0 = s4 = -s1`, on which its positive semidefinite denominator collapses to `2*(3*X0^2 + X1^2)^2` and cuts real curves via the exact square-root program in `slices/divisors/tie-offblock-ytype-d4-strict-rational.json`. One tie retains its own unrestricted section and camera. Coupled pair restricts to `X0 = 0`, where `D = Y0^4` via `slices/divisors/coupled-pair-rational-d4-strict.json`.

The central holdout, its pole-two target and its character-separating bundle share one unrestricted four-plane and camera. On this section `X_i` and `Y_i` have opposite phase signs for each `i`. The first pole-two resultant cuts out real curves and the second contributes isolated points. Check both endpoint resultants when changing the section.

The two quadric-contact targets also share a view. The display program for `quadric-contact-broken` uses a positive multiplier on the saved section. Recheck positivity and update its slice restriction if the section changes.

`one-reflection` and `one-reflection-y2-sector` share an unrestricted four-plane and camera. The residual sector's degree-60 denominator gives visible curves on this section. The transverse sector displays the degree-408 norm of the bitangent product. Its program is restricted to the saved section. Changing the section also affects the homepage.

`symmetric-sextic-residual` uses a saved, refined trace of the degree-342 denominator. After any change to the section or display transform, rebuild content and run `python3 scripts/symmetric_curves.py` to regenerate the curves. See [visualization maintenance](../MAINTAINING.md#visualization-maintenance).

`cyclic-triple-fano` uses a saved trace of the degree-492 weighted resultant. Keep its section and camera in sync with `cyclic-triple-residual`, which has no such overlay. After a change to the section or display transform, rebuild content and run `OPENBLAS_NUM_THREADS=1 python3 scripts/fano_curves.py`. Check both the closed curves and the isolated points from conjugate sections.
