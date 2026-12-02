// Regenerate the checked-in social card on macOS:
// swift scripts/render-social-preview.swift assets/social-preview.png
// This is a build-time design source; the website only serves the resulting PNG.
import AppKit
import CoreText

let width = 1200
let height = 630
let output = CommandLine.arguments.dropFirst().first ?? "assets/social-preview.png"
let context = CGContext(
    data: nil, width: width, height: height, bitsPerComponent: 8,
    bytesPerRow: width * 4, space: CGColorSpace(name: CGColorSpace.sRGB)!,
    bitmapInfo: CGImageAlphaInfo.noneSkipLast.rawValue
)!
context.setAllowsAntialiasing(true)
context.setShouldAntialias(true)

func color(_ hex: UInt32) -> NSColor {
    NSColor(srgbRed: CGFloat((hex >> 16) & 255) / 255,
            green: CGFloat((hex >> 8) & 255) / 255,
            blue: CGFloat(hex & 255) / 255, alpha: 1)
}

func fontOrFallback(_ names: [String], size: CGFloat) -> NSFont {
    for name in names {
        if let f = NSFont(name: name, size: size) { return f }
    }
    return NSFont.systemFont(ofSize: size)
}

@discardableResult
func drawText(_ value: String, x: CGFloat, baseline: CGFloat, size: CGFloat,
              fonts: [String] = ["Georgia"], ink: UInt32 = 0x171410, kern: CGFloat = 0,
              rightAlign: Bool = false) -> CGFloat {
    let attributed = NSAttributedString(string: value, attributes: [
        .font: fontOrFallback(fonts, size: size),
        .foregroundColor: color(ink),
        .kern: kern
    ])
    let line = CTLineCreateWithAttributedString(attributed)
    let bounds = CTLineGetBoundsWithOptions(line, .useGlyphPathBounds)
    let drawX = rightAlign ? x - bounds.width : x
    precondition(drawX >= 40 && drawX + bounds.maxX < CGFloat(width - 40), "Text exceeds the card's safe area")
    context.textPosition = CGPoint(x: drawX, y: CGFloat(height) - baseline)
    CTLineDraw(line, context)
    return bounds.width
}

// Parchment Light ground and burnt-orange top accent stripe.
context.setFillColor(color(0xF6F2E8).cgColor)
context.fill(CGRect(x: 0, y: 0, width: width, height: height))

context.setFillColor(color(0xB8420E).cgColor)
context.fill(CGRect(x: 0, y: height - 8, width: width, height: 8))

// Top eyebrow kicker.
let monoFonts = ["IBMPlexMono-SemiBold", "Menlo-Bold", "Courier-Bold"]
let monoRegFonts = ["IBMPlexMono", "Menlo-Regular", "Courier"]
let serifFonts = ["Newsreader-Regular", "NewYork-Regular", "Georgia"]
let serifMediumFonts = ["Newsreader-Medium", "NewYork-Medium", "Georgia"]

let kickerW = drawText("ALGEBRAIC GEOMETRY", x: 84, baseline: 84, size: 13.5, fonts: monoFonts, ink: 0xB8420E, kern: 1.8)
let slashW = drawText("/", x: 84 + kickerW + 14, baseline: 84, size: 13.5, fonts: monoRegFonts, ink: 0xD9D0BE, kern: 0)
drawText("OPEN RESEARCH", x: 84 + kickerW + 14 + slashW + 14, baseline: 84, size: 13.5, fonts: monoFonts, ink: 0xB8420E, kern: 1.8)

// Exact vector path of the italic H_bullet brand mark (matching assets/favicon.svg).
context.saveGState()
let scale: CGFloat = 0.22
context.translateBy(x: 118, y: CGFloat(height) - 368)
context.scaleBy(x: scale, y: -scale)

let mark = CGMutablePath()
mark.move(to: CGPoint(x: 237.63, y: -94.12))
mark.addLine(to: CGPoint(x: 347.71, y: -610.95))
mark.addQuadCurve(to: CGPoint(x: 360.12, y: -643.51), control: CGPoint(x: 352.17, y: -632.16))
mark.addQuadCurve(to: CGPoint(x: 386.10, y: -660.34), control: CGPoint(x: 368.08, y: -654.86))
mark.addQuadCurve(to: CGPoint(x: 439.00, y: -669.33), control: CGPoint(x: 404.13, y: -665.82))
mark.addLine(to: CGPoint(x: 446.53, y: -705.08))
mark.addLine(to: CGPoint(x: 176.85, y: -705.08))
mark.addLine(to: CGPoint(x: 169.75, y: -669.33))
mark.addQuadCurve(to: CGPoint(x: 222.08, y: -659.92), control: CGPoint(x: 205.83, y: -665.82))
mark.addQuadCurve(to: CGPoint(x: 241.15, y: -642.22), control: CGPoint(x: 238.33, y: -654.02))
mark.addQuadCurve(to: CGPoint(x: 239.52, y: -609.21), control: CGPoint(x: 243.98, y: -630.42))
mark.addLine(to: CGPoint(x: 129.85, y: -95.86))
mark.addQuadCurve(to: CGPoint(x: 117.68, y: -62.87), control: CGPoint(x: 125.43, y: -74.65))
mark.addQuadCurve(to: CGPoint(x: 91.22, y: -45.17), control: CGPoint(x: 109.92, y: -51.09))
mark.addQuadCurve(to: CGPoint(x: 34.49, y: -35.74), control: CGPoint(x: 72.51, y: -39.25))
mark.addLine(to: CGPoint(x: 26.98, y: 0.0))
mark.addLine(to: CGPoint(x: 296.65, y: 0.0))
mark.addLine(to: CGPoint(x: 303.73, y: -35.74))
mark.addQuadCurve(to: CGPoint(x: 242.31, y: -51.44), control: CGPoint(x: 253.88, y: -40.77))
mark.addQuadCurve(to: CGPoint(x: 237.63, y: -94.12), control: CGPoint(x: 230.74, y: -62.11))
mark.closeSubpath()

mark.move(to: CGPoint(x: 676.43, y: -95.86))
mark.addLine(to: CGPoint(x: 786.07, y: -609.21))
mark.addQuadCurve(to: CGPoint(x: 798.50, y: -642.26), control: CGPoint(x: 790.55, y: -630.45))
mark.addQuadCurve(to: CGPoint(x: 825.39, y: -659.96), control: CGPoint(x: 806.46, y: -654.07))
mark.addQuadCurve(to: CGPoint(x: 881.43, y: -669.33), control: CGPoint(x: 844.31, y: -665.85))
mark.addLine(to: CGPoint(x: 888.53, y: -705.08))
mark.addLine(to: CGPoint(x: 619.29, y: -705.08))
mark.addLine(to: CGPoint(x: 611.76, y: -669.33))
mark.addQuadCurve(to: CGPoint(x: 661.58, y: -660.62), control: CGPoint(x: 646.03, y: -665.87))
mark.addQuadCurve(to: CGPoint(x: 679.97, y: -643.79), control: CGPoint(x: 677.14, y: -655.37))
mark.addQuadCurve(to: CGPoint(x: 678.31, y: -610.95), control: CGPoint(x: 682.79, y: -632.21))
mark.addLine(to: CGPoint(x: 568.21, y: -94.12))
mark.addQuadCurve(to: CGPoint(x: 556.25, y: -61.31), control: CGPoint(x: 563.79, y: -72.90))
mark.addQuadCurve(to: CGPoint(x: 530.70, y: -44.47), control: CGPoint(x: 548.71, y: -49.71))
mark.addQuadCurve(to: CGPoint(x: 476.93, y: -35.74), control: CGPoint(x: 512.70, y: -39.23))
mark.addLine(to: CGPoint(x: 469.42, y: 0.0))
mark.addLine(to: CGPoint(x: 738.66, y: 0.0))
mark.addLine(to: CGPoint(x: 746.18, y: -35.74))
mark.addQuadCurve(to: CGPoint(x: 694.49, y: -45.12), control: CGPoint(x: 710.98, y: -39.23))
mark.addQuadCurve(to: CGPoint(x: 674.99, y: -62.81), control: CGPoint(x: 678.01, y: -51.01))
mark.addQuadCurve(to: CGPoint(x: 676.43, y: -95.86), control: CGPoint(x: 671.97, y: -74.61))
mark.closeSubpath()

mark.move(to: CGPoint(x: 235.23, y: -338.19))
mark.addLine(to: CGPoint(x: 683.35, y: -338.19))
mark.addLine(to: CGPoint(x: 692.76, y: -382.93))
mark.addLine(to: CGPoint(x: 244.62, y: -382.93))
mark.closeSubpath()

mark.addEllipse(in: CGRect(x: 788.5 - 70.0, y: -15.0 - 70.0, width: 140.0, height: 140.0))
context.addPath(mark)
context.setFillColor(color(0x171410).cgColor)
context.fillPath()
context.restoreGState()

// Vertical divider rule.
context.setStrokeColor(color(0xD9D0BE).cgColor)
context.setLineWidth(1.2)
context.move(to: CGPoint(x: 410, y: CGFloat(height) - 165))
context.addLine(to: CGPoint(x: 410, y: CGFloat(height) - 429))
context.strokePath()

// Editorial headline.
let lines = [
    "Open autoresearch targeting the",
    "generalized Hodge conjecture for",
    "sextic fourfolds with an involution."
]
for (index, line) in lines.enumerated() {
    drawText(line, x: 468, baseline: CGFloat(248 + index * 58), size: 42, fonts: serifFonts, ink: 0x171410, kern: -0.4)
}

// Bottom hairline rule and footer.
context.setStrokeColor(color(0xD9D0BE).cgColor)
context.setLineWidth(1.2)
context.move(to: CGPoint(x: 84, y: CGFloat(height) - 515))
context.addLine(to: CGPoint(x: 1116, y: CGFloat(height) - 515))
context.strokePath()

drawText("hodge.computer", x: 84, baseline: 558, size: 28, fonts: serifMediumFonts, ink: 0x171410, kern: -0.4)
drawText("SEXTIC FOURFOLDS · GHC", x: 1116, baseline: 556, size: 13.5, fonts: monoRegFonts, ink: 0x595247, kern: 1.8, rightAlign: true)

let image = NSBitmapImageRep(cgImage: context.makeImage()!)
let png = image.representation(using: .png, properties: [:])!
try png.write(to: URL(fileURLWithPath: output))
print("Wrote \(output): \(width) × \(height), \(png.count) bytes")
